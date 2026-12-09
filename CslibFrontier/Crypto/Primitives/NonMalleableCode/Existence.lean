/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.NonMalleableCode
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance

/-!
# Probabilistic Existence of Non-Malleable Codes

Probabilistic existence of `ε`-non-malleable codes against arbitrary finite tampering families
[DziembowskiPietrzakWichs2018], proved via 3-coloring of loopless functional graphs and
multiplicative Chernoff concentration.

Given a total decoder `d : C → S` with nonempty fibers, `CodingScheme.ofTotalDecoder` encodes a
message `s` uniformly over its fiber `{c | d c = s}` and decodes `c` to `some (d c)`. For any
tampering function `f : C → C`, the canonical simulator `dpwCanonicalSim d f` samples `c ← U(C)`
and outputs `same*` (`none`) on fixed points `f c = c` and `d (f c)` otherwise. Whenever `d`
satisfies the DPW fiber, fixed-point, and 3-colored moving-point concentration bounds
(`IsDPWConcentrated`), `dist_tamperExp_dpwCanonicalSim_le` bounds the statistical distance by
`5 * δ`. Sampling `d : C → S` uniformly at random and taking a union bound over `ℱ` yields
`dpw_probabilistic_existence` whenever `dpwThreshold |S| |ℱ| ε < |C|`.

This module models randomized encodings and simulators semantically as `PMF` distributions; no
machine execution or running-time claim is made.

## Main definitions

* `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.ofTotalDecoder`: uniform-fiber coding
  scheme induced by a surjective total decoder `d : C → S`.
* `Cslib.Crypto.Primitives.NonMalleableCode.dpwCanonicalSim`: canonical DPW simulator for `(d, f)`.
* `Cslib.Crypto.Primitives.NonMalleableCode.IsDPWConcentrated`: deterministic concentration
  predicate (fiber lower bound, fixed-point upper bound, and 3-colored moving-point upper bounds).
* `Cslib.Crypto.Primitives.NonMalleableCode.dpwThreshold`: explicit codeword-space size threshold
  `75 * M / ε² * log (M * (1 + 4 * F * 2^M))`.

## Main results

* `Cslib.Crypto.Primitives.NonMalleableCode.exists_three_coloring_functional_graph`: every loopless
  functional graph on a finite type is 3-colorable.
* `Cslib.Crypto.Primitives.NonMalleableCode.dist_tamperExp_dpwCanonicalSim_le`: deterministic
  `5 * δ` statistical-distance bound for any concentrated decoder `d`.
* `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_fiber_le`,
  `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_subset_fiber_ge`,
  `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_indep_moved_ge`: Chernoff concentration
  bounds for fibers, arbitrary subsets, and independent moved-point sets under a uniformly random
  decoder.
* `Cslib.Crypto.Primitives.NonMalleableCode.exists_dpwConcentrated_decoder`,
  `Cslib.Crypto.Primitives.NonMalleableCode.dpw_probabilistic_existence`: existence of an
  `ε`-non-malleable coding scheme against any finite tampering family `ℱ` once
  `dpwThreshold |S| |ℱ| ε < |C|` [DziembowskiPietrzakWichs2018].

## References

* [S. Dziembowski, K. Pietrzak, and D. Wichs, *Non-Malleable Codes*][DziembowskiPietrzakWichs2018].
-/

public section

namespace Cslib.Crypto.Primitives.NonMalleableCode

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF

/-! ### 1. Three-Coloring of Loopless Functional Graphs -/

/-- Every loopless functional graph on a finite set is 3-colorable: there exists a coloring
`col : C → Fin 3` such that every non-fixed point `c` (`f c ≠ c`) satisfies `col (f c) ≠ col c`. -/
theorem exists_three_coloring_functional_graph {C : Type*} [Finite C] (f : C → C) :
    ∃ col : C → Fin 3, ∀ c : C, f c ≠ c → col (f c) ≠ col c := by
  classical
  have : Fintype C := Fintype.ofFinite C
  suffices h : ∀ (n : ℕ) (S : Finset C), S.card = n →
      ∃ col : C → Fin 3, ∀ c ∈ S, f c ≠ c → f c ∈ S → col (f c) ≠ col c by
    obtain ⟨col, hcol⟩ := h (Fintype.card C) Finset.univ Finset.card_univ
    exact ⟨col, fun c hc => hcol c (Finset.mem_univ c) hc (Finset.mem_univ (f c))⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    exact ⟨fun _ => 0, fun c hc => absurd (Finset.card_eq_zero.mp hS ▸ hc) (Finset.notMem_empty c)⟩
  | succ n ih =>
    intro S hS
    have hpick : ∃ v ∈ S, ∃ u : C, ∀ c ∈ S, f c = v → c = u := by
      by_cases hsrc : ∃ v ∈ S, ∀ u ∈ S, f u ≠ v
      · obtain ⟨v, hv, hno⟩ := hsrc
        exact ⟨v, hv, v, fun c hc hfc => absurd hfc (hno c hc)⟩
      · push Not at hsrc
        have hsub : S ⊆ S.image f := fun v hv =>
          let ⟨u, hu, hfu⟩ := hsrc v hv; hfu ▸ Finset.mem_image_of_mem f hu
        have hinj : Set.InjOn f S := Finset.injOn_of_card_image_eq
          (le_antisymm Finset.card_image_le (Finset.card_le_card hsub))
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨u, hu, hfu⟩ := hsrc v hv
        exact ⟨v, hv, u, fun c hc hfc => hinj hc hu (hfc.trans hfu.symm)⟩
    obtain ⟨v, hv, u, huniq⟩ := hpick
    obtain ⟨col', hcol'⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl)
    have hlt : ({col' u, col' (f v)} : Finset (Fin 3)).card <
        (Finset.univ : Finset (Fin 3)).card :=
      lt_of_le_of_lt Finset.card_le_two (by decide)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨Function.update col' v a, fun c hc hfc hfcS => ?_⟩
    by_cases hcv : c = v
    · subst hcv; rw [Function.update_self, Function.update_of_ne hfc]; exact Ne.symm ha.2
    · by_cases hfv : f c = v
      · have hcu : c = u := huniq c hc hfv
        subst hcu; rw [hfv, Function.update_self, Function.update_of_ne hcv]; exact ha.1
      · rw [Function.update_of_ne hfv, Function.update_of_ne hcv]
        exact hcol' c (Finset.mem_erase.mpr ⟨hcv, hc⟩) hfc (Finset.mem_erase.mpr ⟨hfv, hfcS⟩)

/-! ### 2. Fiber Coding Scheme, Canonical Simulator, and Deterministic Distance Bound -/

/-- Uniform-fiber coding scheme induced by a total decoder `d : C → S` with nonempty fibers:
`encode s` samples uniformly from `{c | d c = s}` and `decode c = some (d c)`. -/
@[expose] noncomputable def CodingScheme.ofTotalDecoder {S C : Type*} [Fintype C] [DecidableEq S]
    (d : C → S) (hd : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty) :
    CodingScheme S C where
  encode s := uniformOfFinset (Finset.univ.filter fun c => d c = s) (hd s)
  decode c := some (d c)
  correct s c hc := by
    have hmem := (mem_support_uniformOfFinset_iff (hd s) c).mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]

/-- Canonical DPW simulator for a total decoder `d : C → S` and tampering function `f : C → C`:
sample `c ← U(C)` and output `same*` (`none`) if `f c = c`, otherwise `d (f c)`. -/
@[expose] noncomputable def dpwCanonicalSim {S C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (d : C → S) (f : C → C) : PMF (Option (Option S)) :=
  (uniformOfFintype C).map fun c => if f c = c then none else some (some (d (f c)))

/-- Evaluating `dpwCanonicalSim d f` on `s` maps uniform `c ← U(C)` to `some s` on fixed points
and `some (d (f c))` elsewhere. -/
theorem evalSim_dpwCanonicalSim {S C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (d : C → S) (f : C → C) (s : S) :
    evalSim (dpwCanonicalSim d f) s =
      (uniformOfFintype C).map fun c => some (if f c = c then s else d (f c)) := by
  simp only [evalSim, dpwCanonicalSim, PMF.map_comp]
  congr 1
  funext c
  by_cases hfc : f c = c <;> simp [hfc]

/-- Deterministic DPW concentration conditions for a total decoder `d : C → S`, tampering function
`f : C → C`, 3-coloring `col : C → Fin 3`, and error tolerance `δ` (with `μ = |C| / |S|`):
1. Every fiber `{c | d c = s}` has size strictly above `(1 - δ) * μ`.
2. On fixed points `Fix f = {c | f c = c}`, every fiber exceeds its expectation by `< δ * μ`.
3. On each color class `V_k = {c | f c ≠ c ∧ col c = k}`, every `(s, T)` event exceeds its
   expectation by less than `δ * μ`. -/
@[expose] def IsDPWConcentrated {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S]
    [DecidableEq C] (d : C → S) (f : C → C) (col : C → Fin 3) (δ : ℝ) : Prop :=
  let μ : ℝ := (Fintype.card C : ℝ) / (Fintype.card S : ℝ)
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  (∀ s : S, (1 - δ) * μ < ((Finset.univ.filter fun c => d c = s).card : ℝ)) ∧
  (∀ s : S, ((Fix.filter fun c => d c = s).card : ℝ) <
      (Fix.card : ℝ) / (Fintype.card S : ℝ) + δ * μ) ∧
  (∀ (k : Fin 3) (s : S) (T : Finset S),
      ((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) <
        ((V k |>.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) + δ * μ)

/-- Every concentrated decoder with `δ < 1` has nonempty fibers. -/
theorem IsDPWConcentrated.fiber_nonempty {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [Nonempty C] [DecidableEq S] [DecidableEq C] {d : C → S} {f : C → C} {col : C → Fin 3}
    {δ : ℝ} (hδ1 : δ < 1) (hd : IsDPWConcentrated d f col δ) (s : S) :
    (Finset.univ.filter fun c => d c = s).Nonempty := by
  have hμpos : (0 : ℝ) < (Fintype.card C : ℝ) / (Fintype.card S : ℝ) :=
    div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun c => d c = s).card : ℝ) :=
    lt_trans (mul_pos (sub_pos.mpr hδ1) hμpos) (hd.1 s)
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

private theorem toOuterMeasure_some_image_toReal {S : Type*} [Finite S]
    (p : PMF (Option S)) (T : Finset S) :
    (p.toOuterMeasure ((some : S → Option S) '' (T : Set S))).toReal =
      ∑ t ∈ T, (p (some t)).toReal := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [toOuterMeasure_apply_toReal]
  have hcongr :
      (∑ a : Option S, if a ∈ (some : S → Option S) '' (T : Set S) then (p a).toReal else 0) =
        ∑ a ∈ T.image some, (p a).toReal := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
  rw [hcongr, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

/-- Real tampering probability mass on `some '' T` for `CodingScheme.ofTotalDecoder d hd`. -/
theorem sum_tamperExp_ofTotalDecoder_toReal {S C : Type*} [Finite S] [Fintype C] [DecidableEq S]
    (d : C → S) (hd : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty)
    (f : C → C) (s : S) (T : Finset S) :
    ∑ t ∈ T, (tamperExp (CodingScheme.ofTotalDecoder d hd) f s (some t)).toReal =
      (((Finset.univ.filter fun c => d c = s).filter fun c => d (f c) ∈ T).card : ℝ) /
        ((Finset.univ.filter fun c => d c = s).card : ℝ) := by
  rw [← toOuterMeasure_some_image_toReal]
  simp only [tamperExp, CodingScheme.ofTotalDecoder, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : C => some (d (f c))) ⁻¹' ((some : S → Option S) '' (T : Set S)) =
      {c : C | d (f c) ∈ T} := by ext c; simp
  rw [hpre, toOuterMeasure_uniformOfFinset_toReal]
  rfl

/-- Simulated tampering probability mass on `some '' T` for `dpwCanonicalSim d f`. -/
theorem sum_evalSim_dpwCanonicalSim_toReal {S C : Type*} [Finite S] [Fintype C] [Nonempty C]
    [DecidableEq S] [DecidableEq C] (d : C → S) (f : C → C) (s : S) (T : Finset S) :
    ∑ t ∈ T, (evalSim (dpwCanonicalSim d f) s (some t)).toReal =
      ((Finset.univ.filter fun c : C => (if f c = c then s else d (f c)) ∈ T).card : ℝ) /
        (Fintype.card C : ℝ) := by
  rw [← toOuterMeasure_some_image_toReal, evalSim_dpwCanonicalSim, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : C => some (if f c = c then s else d (f c))) ⁻¹'
      ((some : S → Option S) '' (T : Set S)) =
      {c : C | (if f c = c then s else d (f c)) ∈ T} := by ext c; simp
  rw [hpre, toOuterMeasure_uniformOfFintype_toReal]
  rfl

private theorem card_filter_eq_fixed_add_sum_colored {C : Type*} [Fintype C] [DecidableEq C]
    (f : C → C) (col : C → Fin 3) (P : C → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ((Finset.univ.filter fun c => f c = c).filter P).card +
        ∑ k : Fin 3, ((Finset.univ.filter fun c => f c ≠ c ∧ col c = k).filter P).card := by
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  have hunion : Finset.univ.filter P =
      (Fix.filter P) ∪ (Finset.univ : Finset (Fin 3)).biUnion (fun k => (V k).filter P) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Fix, V]
    refine ⟨fun hP => ?_, fun h => by rcases h with ⟨_, hP⟩ | ⟨_, _, hP⟩ <;> exact hP⟩
    by_cases hfc : f c = c
    · exact Or.inl ⟨hfc, hP⟩
    · exact Or.inr ⟨col c, ⟨hfc, rfl⟩, hP⟩
  have hdisj1 : Disjoint (Fix.filter P)
      ((Finset.univ : Finset (Fin 3)).biUnion (fun k => (V k).filter P)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fix, Finset.mem_biUnion, V] at hc1 hc2
    rcases hc2 with ⟨_, ⟨hfc, _⟩, _⟩; exact hfc hc1.1
  have hdisj2 : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun k => (V k).filter P) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hc1 hc2
    exact hne (hc1.1.2.symm.trans hc2.1.2)
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]

/-- **Deterministic DPW distance bound**: if a total decoder `d : C → S` is `δ`-concentrated for
`(f, col)` with `0 ≤ δ < 1`, then `CodingScheme.ofTotalDecoder d _` is within statistical distance
`5 * δ` of `dpwCanonicalSim d f` for every message `s : S`. -/
theorem dist_tamperExp_dpwCanonicalSim_le {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [Nonempty C] [DecidableEq S] [DecidableEq C] (d : C → S) (f : C → C) (col : C → Fin 3)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hd : IsDPWConcentrated d f col δ) (s : S) :
    dist (tamperExp (CodingScheme.ofTotalDecoder d (hd.fiber_nonempty hδ1)) f s)
      (evalSim (dpwCanonicalSim d f) s) ≤ 5 * δ := by
  set M : ℝ := (Fintype.card S : ℝ); set N : ℝ := (Fintype.card C : ℝ); set μ : ℝ := N / M
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hμpos : 0 < μ := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hMpos
  let cs := CodingScheme.ofTotalDecoder d (hd.fiber_nonempty hδ1)
  let p := tamperExp cs f s; let q := evalSim (dpwCanonicalSim d f) s
  let T : Finset S := Finset.univ.filter fun t : S => (q (some t)).toReal < (p (some t)).toReal
  have hdist : dist p q = (∑ t ∈ T, (p (some t)).toReal) - ∑ t ∈ T, (q (some t)).toReal := by
    rw [dist_eq_sum_filter_lt]
    have hfilt : Finset.univ.filter (fun a : Option S => (q a).toReal < (p a).toReal) =
        T.image some := by
      ext (_ | t)
      · have hp0 : p none = 0 := by
          simp [p, tamperExp, cs, CodingScheme.ofTotalDecoder, PMF.map_apply]
        have hq0 : q none = 0 := by
          rw [show q = _ from evalSim_dpwCanonicalSim d f s]; simp [PMF.map_apply]
        simp [hp0, hq0]
      · simp [T]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), Finset.sum_sub_distrib]
  rw [hdist, sum_tamperExp_ofTotalDecoder_toReal, sum_evalSim_dpwCanonicalSim_toReal]
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  set C_T : ℝ := (((Finset.univ.filter fun c => d c = s).filter fun c => d (f c) ∈ T).card : ℝ)
  set D_T : ℝ := ((Finset.univ.filter fun c => (if f c = c then s else d (f c)) ∈ T).card : ℝ)
  set m : ℝ := ((Finset.univ.filter fun c => d c = s).card : ℝ)
  have hC : C_T = (if s ∈ T then ((Fix.filter fun c => d c = s).card : ℝ) else 0) +
      ∑ k : Fin 3, ((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) := by
    have hfix : (Fix.filter fun c => d c = s ∧ d (f c) ∈ T).card =
        if s ∈ T then (Fix.filter fun c => d c = s).card else 0 := by
      split_ifs with hsT
      · congr 1; ext c; simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by rw [h1, h2]; exact hsT⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc ⟨hcs, hT⟩; simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [hc, hcs] at hT; exact hsT hT
    dsimp only [C_T]
    rw [Finset.filter_filter, card_filter_eq_fixed_add_sum_colored f col, hfix,
      Nat.cast_add, Nat.cast_sum]
    split_ifs <;> simp [V]
  have hD : D_T = (if s ∈ T then (Fix.card : ℝ) else 0) +
      ∑ k : Fin 3, ((V k |>.filter fun c => d (f c) ∈ T).card : ℝ) := by
    have hfix : (Fix.filter fun c => (if f c = c then s else d (f c)) ∈ T).card =
        if s ∈ T then Fix.card else 0 := by
      split_ifs with hsT
      · congr 1; ext c; simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, by simp [h, hsT]⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [hc, hsT]
    have hV : ∀ k : Fin 3, (V k |>.filter fun c => (if f c = c then s else d (f c)) ∈ T).card =
        (V k |>.filter fun c => d (f c) ∈ T).card := fun k => by
      congr 1; ext c; simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, h2⟩, hT⟩ => ⟨⟨h1, h2⟩, by simpa [h1] using hT⟩,
        fun ⟨⟨h1, h2⟩, hT⟩ => ⟨⟨h1, h2⟩, by simpa [h1] using hT⟩⟩
    dsimp only [D_T]
    rw [card_filter_eq_fixed_add_sum_colored f col, hfix, Finset.sum_congr rfl fun k _ => hV k,
      Nat.cast_add, Nat.cast_sum]
    split_ifs <;> simp
  have hm_pos : 0 < m := lt_trans (mul_pos (sub_pos.mpr hδ1) hμpos) (hd.1 s)
  have hterm1 : C_T / m - C_T / μ ≤ δ := by
    rw [show C_T / m - C_T / μ = (C_T / m) * (1 - m / μ) by field_simp]
    have h1m : 1 - m / μ < δ := by linarith [(lt_div_iff₀ hμpos).mpr (hd.1 s)]
    by_cases hsign : 0 ≤ 1 - m / μ
    · have hle1 : C_T / m ≤ 1 :=
        (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      linarith [mul_le_mul_of_nonneg_right hle1 hsign]
    · have hC0 : 0 ≤ C_T := Nat.cast_nonneg _
      linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hC0 hm_pos.le) (le_of_not_ge hsign)]
  have hterm2 : C_T / μ - D_T / N ≤ 4 * δ := by
    rw [show D_T / N = (D_T / M) / μ by simp only [μ]; field_simp, ← sub_div, div_le_iff₀ hμpos,
      hC, hD, add_div, Finset.sum_div]
    have hfix_le : (if s ∈ T then ((Fix.filter fun c => d c = s).card : ℝ) else 0) -
        (if s ∈ T then (Fix.card : ℝ) else 0) / M ≤ δ * μ := by
      split_ifs
      · linarith [hd.2.1 s]
      · simp only [zero_div, sub_self]; exact mul_nonneg hδ0 hμpos.le
    have hmove_le : (∑ k : Fin 3, ((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)) -
        (∑ k : Fin 3, ((V k |>.filter fun c => d (f c) ∈ T).card : ℝ) / M) ≤ 3 * (δ * μ) := by
      rw [← Finset.sum_sub_distrib]
      have hsum : ∑ k : Fin 3, (((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) -
          ((V k |>.filter fun c => d (f c) ∈ T).card : ℝ) / M) ≤ ∑ _k : Fin 3, δ * μ :=
        Finset.sum_le_sum fun k _ => by linarith [hd.2.2 k s T]
      simpa using hsum
    linarith
  linarith

/-! ### 3. Chernoff Concentration for a Uniformly Random Decoder -/

/-- Fiber lower-tail bound for a uniformly random decoder `d : C → S`. -/
theorem toOuterMeasure_fiber_le {S C : Type*} [Fintype S] [Nonempty S] [Fintype C] [DecidableEq S]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (s : S) :
    ((pi (fun _ : C => uniformOfFintype S)).toOuterMeasure
        {d | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤
          (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))}).toReal ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) / 3)) := by
  let score : C → S → ℝ := fun _ a => if a = s then 1 else 0
  have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := fun _ a _ => by
    dsimp [score]; split_ifs <;> norm_num
  have hmean : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
      (Fintype.card C : ℝ) / (Fintype.card S : ℝ) := by
    have hinner : ∀ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
        (Fintype.card S : ℝ)⁻¹ := fun _ => by
      rw [Finset.sum_eq_single s]
      · simp [score, uniformOfFintype_apply]
      · intro a _ has; simp [score, has]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  have hset : {d : C → S | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤
      (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))} =
      {d : C → S | ∑ c : C, score c (d c) ≤
        (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))} := by
    ext d; simp [score, Finset.sum_boole]
  rw [hset]
  refine (pi_sum_le_one_sub_mul (fun _ : C => uniformOfFintype S) score hscore
    (le_of_eq hmean.symm) hδ0).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

/-- Subset fiber upper-tail bound for a uniformly random decoder `d : C → S`: for any
`A : Finset C`, `|{c ∈ A | d c = s}|` exceeds `|A| / |S| + δ * (|C| / |S|)` with probability at
most `exp (-(δ² * (|C| / |S|) / 3))`. -/
theorem toOuterMeasure_subset_fiber_ge {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [DecidableEq S] (A : Finset C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : S) :
    ((pi (fun _ : C => uniformOfFintype S)).toOuterMeasure
        {d | (A.card : ℝ) / (Fintype.card S : ℝ) +
            δ * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) ≤
          ((A.filter fun c => d c = s).card : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) / 3)) := by
  classical
  let score : C → S → ℝ := fun c a => if c ∈ A ∧ a = s then 1 else 0
  have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := fun _ a _ => by
    dsimp [score]; split_ifs <;> norm_num
  have hmean : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
      (A.card : ℝ) / (Fintype.card S : ℝ) := by
    have hinner : ∀ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
        if c ∈ A then (Fintype.card S : ℝ)⁻¹ else 0 := fun c => by
      by_cases hc : c ∈ A
      · rw [ite_eq_left hc, Finset.sum_eq_single s]
        · simp [score, hc, uniformOfFintype_apply]
        · intro a _ has; simp [score, hc, has]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun _ _ => by simp [score, hc]
    simp only [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hmean_le : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a ≤
      (Fintype.card C : ℝ) / (Fintype.card S : ℝ) := by
    rw [hmean]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ A)) (Nat.cast_nonneg _)
  have hset : {d : C → S | (A.card : ℝ) / (Fintype.card S : ℝ) +
      δ * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) ≤
      ((A.filter fun c => d c = s).card : ℝ)} =
      {d : C → S | (∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a) +
        δ * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) ≤ ∑ c : C, score c (d c)} := by
    ext d; rw [hmean]
    have hsum : (∑ c : C, score c (d c)) = ((A.filter fun c => d c = s).card : ℝ) := by
      rw [Finset.sum_boole]; congr 2; ext c; simp
    simp only [Set.mem_ofPred_eq, hsum]
  rw [hset]
  exact pi_sum_ge_mean_add_mul_of_mean_le _ score hscore hmean_le hδ0 hδ1

private def combineSplit {C S : Type*} [DecidableEq C] (V : Finset C)
    (d_out : {c : C // c ∉ V} → S) (d_in : {c : C // c ∈ V} → S) : C → S :=
  fun c => if h : c ∈ V then d_in ⟨c, h⟩ else d_out ⟨c, h⟩

private theorem pi_uniform_eq_bind_split {C S : Type*} [Fintype C] [DecidableEq C]
    [Fintype S] [Nonempty S] (V : Finset C) :
    pi (fun _ : C => uniformOfFintype S) =
      (pi (fun _ : {c : C // c ∉ V} => uniformOfFintype S)).bind fun d_out =>
        (pi (fun _ : {c : C // c ∈ V} => uniformOfFintype S)).map fun d_in =>
          combineSplit V d_out d_in := by
  let e : (({c : C // c ∉ V} → S) × ({c : C // c ∈ V} → S)) ≃ (C → S) :=
    { toFun := fun p => combineSplit V p.1 p.2
      invFun := fun d => (fun c => d c.val, fun c => d c.val)
      left_inv := fun ⟨_, _⟩ => by ext c <;> simp [combineSplit, c.property]
      right_inv := fun d => by ext c; by_cases h : c ∈ V <;> simp [combineSplit, h] }
  rw [pi_uniformOfFintype, pi_uniformOfFintype, pi_uniformOfFintype,
    uniformOfFintype_bind_map (combineSplit V)]
  exact (uniformOfFintype_map_equiv e).symm

/-- Moved-point upper-tail bound on an independent set `V : Finset C` (`∀ c ∈ V, f c ∉ V`):
conditioning on `d` outside `V`, the values `d (f c)` for `c ∈ V` are fixed while `d c` remain
i.i.d. uniform on `S`. -/
theorem toOuterMeasure_indep_moved_ge {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [DecidableEq S] (f : C → C) (V : Finset C) (hV : ∀ c ∈ V, f c ∉ V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : S) (T : Finset S) :
    ((pi (fun _ : C => uniformOfFintype S)).toOuterMeasure
        {d | ((V.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) +
            δ * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) ≤
          ((V.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) / 3)) := by
  classical
  set μ : ℝ := (Fintype.card C : ℝ) / (Fintype.card S : ℝ)
  set p₀ : ℝ := Real.exp (-(δ ^ 2 * μ / 3))
  rw [pi_uniform_eq_bind_split V, toOuterMeasure_bind_toReal]
  have hstep : ∀ d_out : {c : C // c ∉ V} → S,
      (((pi (fun _ : {c : C // c ∈ V} => uniformOfFintype S)).map
          (combineSplit V d_out)).toOuterMeasure
        {d | ((V.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
          ((V.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}).toReal ≤ p₀ := fun d_out => by
    rw [PMF.toOuterMeasure_map_apply]
    let score : {c : C // c ∈ V} → S → ℝ := fun c a =>
      if d_out ⟨f c.val, hV c.val c.property⟩ ∈ T ∧ a = s then 1 else 0
    have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 :=
      fun _ a _ => by dsimp [score]; split_ifs <;> norm_num
    let M_out : Finset {c : C // c ∈ V} :=
      Finset.univ.filter fun c => d_out ⟨f c.val, hV c.val c.property⟩ ∈ T
    have hmean : ∑ c : {c : C // c ∈ V}, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
        (M_out.card : ℝ) / (Fintype.card S : ℝ) := by
      have hinner : ∀ c : {c : C // c ∈ V},
          ∑ a : S, (uniformOfFintype S a).toReal * score c a =
            if d_out ⟨f c.val, hV c.val c.property⟩ ∈ T then (Fintype.card S : ℝ)⁻¹ else 0 :=
        fun c => by
          by_cases hc : d_out ⟨f c.val, hV c.val c.property⟩ ∈ T
          · rw [ite_eq_left hc, Finset.sum_eq_single s]
            · simp [score, hc, uniformOfFintype_apply]
            · intro a _ has; simp [score, hc, has]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun _ _ => by simp [score, hc]
      simp only [hinner, M_out, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hmean_le : ∑ c : {c : C // c ∈ V}, ∑ a : S, (uniformOfFintype S a).toReal * score c a ≤
        μ := by
      rw [hmean]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_univ M_out).trans ((Fintype.card_coe V).le.trans (Finset.card_le_univ V))))
        (Nat.cast_nonneg _)
    have hpre : combineSplit V d_out ⁻¹'
        {d | ((V.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
          ((V.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)} =
        {d_in | (∑ c : {c : C // c ∈ V}, ∑ a : S, (uniformOfFintype S a).toReal * score c a) +
          δ * μ ≤ ∑ c : {c : C // c ∈ V}, score c (d_in c)} := by
      ext d_in; rw [hmean]; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hcard_M : (V.filter fun c => combineSplit V d_out d_in (f c) ∈ T).card = M_out.card :=
        Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩)
          (fun c hc => by
            rcases Finset.mem_filter.mp hc with ⟨hcV, hT⟩
            simpa [M_out, combineSplit, hV c hcV] using hT)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨c, hcV⟩ hcM => ⟨c, Finset.mem_filter.mpr ⟨hcV, by
            simp only [M_out, Finset.mem_filter, Finset.mem_univ, true_and] at hcM
            simpa [combineSplit, hV c hcV] using hcM⟩, rfl⟩)
      have hsum_B : (∑ c : {c : C // c ∈ V}, score c (d_in c)) =
          ((V.filter fun c => combineSplit V d_out d_in c = s ∧
            combineSplit V d_out d_in (f c) ∈ T).card : ℝ) := by
        rw [Finset.sum_boole]; congr 1
        refine Finset.card_bij (fun c _ => c.val) (fun ⟨c, hcV⟩ hc => ?_)
          (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact ⟨hcV, by simp [combineSplit, hcV, hc.2], by simp [combineSplit, hV c hcV, hc.1]⟩
        · rcases Finset.mem_filter.mp hc with ⟨hcV, hcs, hT⟩
          exact ⟨⟨c, hcV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [combineSplit, hV c hcV] using hT, by simpa [combineSplit, hcV] using hcs⟩, rfl⟩
      rw [hcard_M, hsum_B]
    rw [hpre]
    exact pi_sum_ge_mean_add_mul_of_mean_le _ score hscore hmean_le hδ0 hδ1
  calc ∑ d_out, (pi _ d_out).toReal * _
      ≤ ∑ d_out, (pi _ d_out).toReal * p₀ :=
        Finset.sum_le_sum fun d_out _ =>
          mul_le_mul_of_nonneg_left (hstep d_out) ENNReal.toReal_nonneg
    _ = p₀ := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-! ### 4. DPW Threshold and Probabilistic Existence Theorem -/

/-- Explicit codeword-space size threshold for `dpw_probabilistic_existence`:
`75 * M / ε² * log (M * (1 + 4 * F * 2^M))`. -/
@[expose] noncomputable def dpwThreshold (M F : ℕ) (ε : ℝ) : ℝ :=
  75 * (M : ℝ) / ε ^ 2 * Real.log ((M : ℝ) * (1 + 4 * (F : ℝ) * (2 : ℝ) ^ M))

/-- Exceeding `dpwThreshold M F ε` makes the DPW union-bound product strictly less than `1`. -/
theorem mul_exp_neg_lt_one_of_dpwThreshold_lt {M F N : ℕ} {ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hN : dpwThreshold M F ε < (N : ℝ)) :
    (M : ℝ) * (1 + 4 * (F : ℝ) * (2 : ℝ) ^ M) *
      Real.exp (-((ε / 5) ^ 2 * ((N : ℝ) / (M : ℝ)) / 3)) < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set A : ℝ := (M : ℝ) * (1 + 4 * (F : ℝ) * (2 : ℝ) ^ M)
  have hApos : 0 < A := by positivity
  have hexp_eq : -((ε / 5) ^ 2 * ((N : ℝ) / (M : ℝ)) / 3) =
      -(ε ^ 2 * (N : ℝ) / (75 * (M : ℝ))) := by ring
  have hlog_lt : Real.log A < ε ^ 2 * (N : ℝ) / (75 * (M : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left (show 75 * (M : ℝ) / ε ^ 2 * Real.log A < (N : ℝ) from hN)
      (show (0 : ℝ) < ε ^ 2 / (75 * (M : ℝ)) by positivity)
    have hcancel : ε ^ 2 / (75 * (M : ℝ)) * (75 * (M : ℝ) / ε ^ 2 * Real.log A) = Real.log A := by
      field_simp
    rwa [hcancel, div_mul_eq_mul_div] at hmul
  have hexp_lt : Real.exp (Real.log A + -(ε ^ 2 * (N : ℝ) / (75 * (M : ℝ)))) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  rw [hexp_eq]
  rwa [Real.exp_add, Real.exp_log hApos] at hexp_lt

/-- Union-bound existence of a total decoder `d : C → S` whose fibers all exceed `(1 - ε / 5) * μ`
and which is simultaneously `(ε / 5)`-concentrated for every tampering function `f ∈ ℱ`. -/
theorem exists_dpwConcentrated_decoder {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (ℱ : Finset (C → C)) (col : (C → C) → C → Fin 3)
    (hcol : ∀ f : C → C, ∀ c : C, f c ≠ c → col f (f c) ≠ col f c) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hN : dpwThreshold (Fintype.card S) ℱ.card ε < (Fintype.card C : ℝ)) :
    ∃ d : C → S,
      (∀ s : S, (1 - ε / 5) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) <
          ((Finset.univ.filter fun c => d c = s).card : ℝ)) ∧
        ∀ f ∈ ℱ, IsDPWConcentrated d f (col f) (ε / 5) := by
  set M : ℕ := Fintype.card S; set N : ℕ := Fintype.card C
  set δ : ℝ := ε / 5; set μ : ℝ := (N : ℝ) / (M : ℝ)
  set P : PMF (C → S) := pi (fun _ : C => uniformOfFintype S)
  set p₀ : ℝ := Real.exp (-(δ ^ 2 * μ / 3))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  let Fix (f : C → C) : Finset C := Finset.univ.filter fun c => f c = c
  let V (f : C → C) (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col f c = k
  let E₁ (s : S) : Set (C → S) :=
    {d | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤ (1 - δ) * μ}
  let E₂ (f : C → C) (s : S) : Set (C → S) :=
    {d | ((Fix f).card : ℝ) / (M : ℝ) + δ * μ ≤ (((Fix f).filter fun c => d c = s).card : ℝ)}
  let E₃ (f : C → C) (k : Fin 3) (s : S) (T : Finset S) : Set (C → S) :=
    {d | (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) / (M : ℝ) + δ * μ ≤
      (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}
  let Bad₁ := ⋃ s ∈ (Finset.univ : Finset S), E₁ s
  let Bad₂ := ⋃ f ∈ ℱ, ⋃ s ∈ (Finset.univ : Finset S), E₂ f s
  let Bad₃ := ⋃ f ∈ ℱ, ⋃ k ∈ (Finset.univ : Finset (Fin 3)),
    ⋃ s ∈ (Finset.univ : Finset S), ⋃ T ∈ (Finset.univ : Finset (Finset S)), E₃ f k s T
  let Bad := Bad₁ ∪ (Bad₂ ∪ Bad₃)
  have hBad₁ : (P.toOuterMeasure Bad₁).toReal ≤ (M : ℝ) * p₀ :=
    (toOuterMeasure_toReal_biUnion_finset_le P Finset.univ E₁).trans <|
      (Finset.sum_le_sum fun s _ => toOuterMeasure_fiber_le hδ0 s).trans
        (le_of_eq (by simp [M, N, μ, p₀]))
  have hBad₂ : (P.toOuterMeasure Bad₂).toReal ≤ (ℱ.card : ℝ) * (M : ℝ) * p₀ :=
    (toOuterMeasure_toReal_biUnion_finset_le P ℱ _).trans <|
      (Finset.sum_le_sum fun f _ =>
        (toOuterMeasure_toReal_biUnion_finset_le P Finset.univ (E₂ f)).trans
        (Finset.sum_le_sum fun s _ => toOuterMeasure_subset_fiber_ge (Fix f) hδ0 hδ1 s)).trans
        (le_of_eq (by simp [M, N, μ, p₀, mul_assoc]))
  have hBad₃ : (P.toOuterMeasure Bad₃).toReal ≤ (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M * p₀ := by
    have hV_indep : ∀ f k c, c ∈ V f k → f c ∉ V f k := fun f k c hc hfc => by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hc hfc
      exact hcol f c hc.1 (hfc.2.trans hc.2.symm)
    refine (toOuterMeasure_toReal_biUnion_finset_le P ℱ _).trans <|
      (Finset.sum_le_sum fun f _ =>
        (toOuterMeasure_toReal_biUnion_finset_le P Finset.univ _).trans
        (Finset.sum_le_sum fun k _ =>
          (toOuterMeasure_toReal_biUnion_finset_le P Finset.univ _).trans
          (Finset.sum_le_sum fun s _ =>
            (toOuterMeasure_toReal_biUnion_finset_le P Finset.univ (E₃ f k s)).trans
            (Finset.sum_le_sum fun T _ =>
              toOuterMeasure_indep_moved_ge f (V f k) (hV_indep f k) hδ0 hδ1 s T)))).trans ?_
    exact le_of_eq (by simp [M, N, μ, p₀, Fintype.card_finset, mul_assoc])
  have hBad_lt : (P.toOuterMeasure Bad).toReal < 1 := by
    have h12 := ENNReal.toReal_le_add (MeasureTheory.measure_union_le Bad₁ (Bad₂ ∪ Bad₃))
      (toOuterMeasure_ne_top P _) (toOuterMeasure_ne_top P _)
    have h23 := ENNReal.toReal_le_add (MeasureTheory.measure_union_le Bad₂ Bad₃)
      (toOuterMeasure_ne_top P _) (toOuterMeasure_ne_top P _)
    have hFM : (ℱ.card : ℝ) * (M : ℝ) ≤ (ℱ.card : ℝ) * (M : ℝ) * (2 : ℝ) ^ M :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hcoeff : (M : ℝ) + (ℱ.card : ℝ) * (M : ℝ) + (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M ≤
        (M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M) := by linarith
    have hle : (P.toOuterMeasure Bad).toReal ≤
        (M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M) * p₀ :=
      (by linarith : (P.toOuterMeasure Bad).toReal ≤
        ((M : ℝ) + (ℱ.card : ℝ) * (M : ℝ) + (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M) * p₀).trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    exact hle.trans_lt (mul_exp_neg_lt_one_of_dpwThreshold_lt Fintype.card_pos hε0 hN)
  obtain ⟨d, hd_good, _⟩ := (toOuterMeasure_toReal_pos_iff P Badᶜ).mp
    (by linarith [toOuterMeasure_toReal_add_compl P Bad])
  have hd₁ : ∀ s : S, (1 - δ) * μ < ((Finset.univ.filter fun c => d c = s).card : ℝ) := fun s => by
    by_contra hle; push Not at hle; exact hd_good (Or.inl (Set.mem_biUnion (Finset.mem_univ s) hle))
  refine ⟨d, hd₁, fun f hf => ⟨hd₁, fun s => ?_, fun k s T => ?_⟩⟩
  · by_contra hle; push Not at hle
    exact hd_good (Or.inr (Or.inl (Set.mem_biUnion hf (Set.mem_biUnion (Finset.mem_univ s) hle))))
  · by_contra hle; push Not at hle
    exact hd_good (Or.inr (Or.inr (Set.mem_biUnion hf (Set.mem_biUnion (Finset.mem_univ k)
      (Set.mem_biUnion (Finset.mem_univ s) (Set.mem_biUnion (Finset.mem_univ T) hle))))))

/-- **DPW probabilistic existence theorem** [DziembowskiPietrzakWichs2018]: for any finite nonempty
message space `S` and codeword space `C`, any finite family `ℱ` of tampering functions `C → C`,
and any `0 < ε ≤ 1`, if `dpwThreshold |S| ℱ.card ε < |C|`, then there exists a coding scheme
`cs : CodingScheme S C` that is `ε`-non-malleable with respect to `ℱ`. -/
theorem dpw_probabilistic_existence {S C : Type*} [Fintype S] [Nonempty S]
    [Fintype C] [Nonempty C] (ℱ : Finset (C → C)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : dpwThreshold (Fintype.card S) ℱ.card ε < (Fintype.card C : ℝ)) :
    ∃ cs : CodingScheme S C, IsNonMalleableCode cs (ℱ : Set (C → C)) ε := by
  classical
  choose col hcol using fun f : C → C => exists_three_coloring_functional_graph f
  obtain ⟨d, hd₁, hd⟩ := exists_dpwConcentrated_decoder ℱ col hcol hε0 hε1 hN
  have hδ0 : 0 ≤ ε / 5 := by positivity
  have hδ1 : ε / 5 < 1 := by linarith
  have hμpos : (0 : ℝ) < (Fintype.card C : ℝ) / (Fintype.card S : ℝ) :=
    div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hd_fib : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty := fun s =>
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_trans (mul_pos (sub_pos.mpr hδ1) hμpos) (hd₁ s)))
  refine ⟨CodingScheme.ofTotalDecoder d hd_fib, fun f hf => ⟨dpwCanonicalSim d f, fun s => ?_⟩⟩
  have hdist := dist_tamperExp_dpwCanonicalSim_le d f (col f) hδ0 hδ1 (hd f hf) s
  linarith

end Cslib.Crypto.Primitives.NonMalleableCode
