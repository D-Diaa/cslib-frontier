/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LowDensityFPSI.ConflictColoring
public import CslibFrontier.Probability.IID

import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ideal-OR Hybrid `ρ`-Low-Density Lifting Compiler for Separated Fuzzy PSI

Original statistical `ρ`-low-density lifting compiler `liftSeparatedFPSI` in the ideal-OR hybrid
model, motivated by Singh, Jia, and Kate ([SinghJiaKate2026], IACR ePrint 2026/441): given a
secret-shared separated fuzzy PSI base protocol `SharedSepFPSI α SV RV cap` on `cap`-point sender
sets, greedily color the `2δ`-conflict graph of a `ρ`-low-density input into `ρ + 1` separated
classes (`lowDensityColoring`), pad each class to fixed public capacity `cap` with separated
out-of-domain dummies (`padClass`), execute `ρ + 1` independent base instances
(`Cslib.Probability.PMF.piFin`), and combine the reconstructed class match bits through the ideal-OR
functionality (`SharedSepFPSI.idealOROut`, `SharedSepFPSI.idealORReceiverView`).

## Model scope vs. Singh–Jia–Kate (ePrint 2026/441)

* Internal locators of `[SinghJiaKate2026]` are not claimed here (PDF not directly opened; only
  bibliographic metadata and the open ePrint `2026/441` abstract were consulted). Compared with the
  abstract, five deliberate scope choices apply:
  1. **Ideal-OR hybrid step (`idealOROut` / `idealORReceiverView`)**: `P.shareS` and `P.shareR`
     define each base instance's Boolean match bit `P.out`, and the ideal-OR hybrid directly hands
     the receiver its per-class base views alongside the single aggregate OR bit without executing
     an interactive 2PC/garbled oblivious-OR protocol (interactive oblivious-OR instantiation is
     tracked under `#14000`).
  2. **Sender-side coloring, no higher-dimensional lifting**: decomposes a `ρ`-low-density sender
     array directly in `α` rather than applying higher-dimensional lifting to relax receiver
     disjointness.
  3. **Single-point receiver query `y : α`**: processes one query `y ∈ Dom` per protocol run
     (multi-point receiver sets compose per point).
  4. **Explicit domain-separated padding (`Dom : Set α`)**: `X` and `y` inhabit a declared input
     domain `Dom`, while `dummy : Fin cap → α` is chosen out-of-domain (`∀ z ∈ Dom, ∀ s, 2 * δ <
     d z (dummy s)`), so `dummy` never depends on the receiver's private query `y`.
  5. **Naive capacity & abstract statistical security**: `lowDensityColoring` may assign up to
     `n` points to class `0` (requiring `cap ≥ max_class_size ≤ n` in general), and simultaneous
     `SenderPrivate` + `ReceiverPrivate` holds statistically only via correlated randomness or
     trusted setup (such as the local witnesses `idealShared` / `noisyShared`); computational
     instantiation remains future work.

## Main definitions

* `Cslib.Crypto.Protocols.LowDensityFPSI.SharedSepFPSI`: secret-shared separated fuzzy PSI base
  interface with `out`, `Correct`, `SenderPrivate`, `ReceiverPrivate`, and ideal-OR hybrid
  projections `idealOROut`, `idealORSenderView`, `idealORReceiverView`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.padClass`: deterministic capacity-padded color-class slice.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI`: the `(ρ + 1)`-instance ideal-OR
  hybrid execution distribution over `Cslib.Probability.PMF.piFin` and `lowDensityColoring`.

## Main results

* `Cslib.Crypto.Protocols.LowDensityFPSI.padClass_apply`: pointwise characterization of `padClass`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_correct`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_idealOROut_iff`: false positives at
  most `(ρ + 1) * εfp`, false negatives at most `εfn`, and exact output over a zero-error base.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_sender_private`: `(ρ + 1) * ε`
  sender privacy against a simulator seeing only `y` and the single OR bit `fuzzyBit d δ X y`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_receiver_private`: `(ρ + 1) * ε`
  receiver privacy.

## Implementation notes

* Reuses `Cslib.Probability.PMF.piFin` (`CslibFrontier.Probability.IID`) and
  `Cslib.Probability.PMF.dist_pi_le_sum` (`CslibFrontier.Probability.StatisticalDistance.Product`)
  via `PMF.piFin_eq_pi`.
* Checked non-vacuity witnesses at the end of the file instantiate `liftSeparatedFPSI` on
  `X = [0, 1, 2, 10]` (`δ = 1, ρ = 2, cap = 2, Dom = {z | |z| ≤ 50}, dummy = [100, 110]`) with
  both a zero-error ideal base (`idealShared`) and a genuinely noisy `(1/4, 1/4, 1/4, 1/4)` base
  (`noisyShared`), checking correctness, exact output, sender privacy, and receiver privacy.

## References

* S. Singh, Y. Jia, and A. Kate, *Fuzzy Private Set Intersection for Real-World Datasets*,
  Cryptology ePrint Archive, Paper 2026/441, 2026 [SinghJiaKate2026].
-/

public section

open Cslib.Probability.PMF
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.LowDensityFPSI

/-! ### 1. Secret-shared separated fuzzy PSI and ideal-OR hybrid projections -/

/-- A separated fuzzy PSI protocol with XOR secret-shared output on `cap`-point sender sets:
`run S y` emits `(senderView, receiverView)`, where `shareS` and `shareR` reconstruct the match
bit `xor (shareS v.1) (shareR v.2)`. -/
structure SharedSepFPSI (α SV RV : Type*) (cap : ℕ) where
  /-- Joint distribution of `(senderView, receiverView)`. -/
  run : (Fin cap → α) → α → PMF (SV × RV)
  /-- Sender's XOR share of the match bit. -/
  shareS : SV → Bool
  /-- Receiver's XOR share of the match bit. -/
  shareR : RV → Bool

namespace SharedSepFPSI

variable {α SV RV : Type*} {cap : ℕ} (P : SharedSepFPSI α SV RV cap)

/-- Reconstructed match bit `shareS ⊕ shareR`. -/
@[expose] def out (v : SV × RV) : Bool := xor (P.shareS v.1) (P.shareR v.2)

/-- Correctness on `2δ`-separated inputs: false positive probability `≤ εfp` and false negative
probability `≤ εfn`. -/
@[expose] def Correct (d : SymmDist α) (δ : ℕ) (εfp εfn : ℝ≥0∞) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y,
    (fuzzyBit d δ S y = false → (P.run S y).toOuterMeasure {v | P.out v = true} ≤ εfp) ∧
    (fuzzyBit d δ S y = true → (P.run S y).toOuterMeasure {v | P.out v = false} ≤ εfn)

/-- Sender privacy against a semi-honest receiver on `2δ`-separated inputs: the receiver's view
and reconstructed bit are `ε`-close to `simR y` paired with the ideal bit. -/
@[expose] def SenderPrivate [Fintype RV] (d : SymmDist α) (δ : ℕ) (simR : α → PMF RV)
    (ε : ℝ) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y,
    dist ((P.run S y).map fun v ↦ (v.2, P.out v))
      ((simR y).map fun r ↦ (r, fuzzyBit d δ S y)) ≤ ε

/-- Receiver privacy against a semi-honest sender on `2δ`-separated inputs: the sender's view is
`ε`-close to a simulator seeing only `S`. -/
@[expose] def ReceiverPrivate [Fintype SV] (d : SymmDist α) (δ : ℕ)
    (simS : (Fin cap → α) → PMF SV) (ε : ℝ) : Prop :=
  ∀ S : Fin cap → α, IsSeparated d δ S → ∀ y, dist ((P.run S y).map Prod.fst) (simS S) ≤ ε

/-- Ideal-OR aggregate match bit over `k` independent base executions. -/
@[expose] def idealOROut {k : ℕ} (v : Fin k → SV × RV) : Bool :=
  decide (∃ t, P.out (v t) = true)

/-- Sender's view in the ideal-OR hybrid execution (per-class base views only). -/
@[expose] def idealORSenderView {k : ℕ} (v : Fin k → SV × RV) : Fin k → SV := fun t ↦ (v t).1

/-- Receiver's view in the ideal-OR hybrid execution: per-class base views paired with the single
ideal-OR output bit `P.idealOROut v`. -/
@[expose] def idealORReceiverView {k : ℕ} (v : Fin k → SV × RV) : (Fin k → RV) × Bool :=
  (fun t ↦ (v t).2, P.idealOROut v)

end SharedSepFPSI

/-! ### 2. Padded class execution and ideal-OR hybrid composition -/

section Lifting

variable {α : Type*} {n cap k : ℕ}

/-- Deterministic capacity-padded sender slice for color class `t` using sorted class indices and
separated out-of-domain dummy padding beyond class size. -/
@[expose] def padClass (X : Fin n → α) (c : Fin n → Fin k) (dummy : Fin cap → α) (t : Fin k) :
    Fin cap → α :=
  fun s ↦ (((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).map X).getD s.val (dummy s)

variable {X : Fin n → α} {c : Fin n → Fin k} {dummy : Fin cap → α} {t : Fin k}

/-- Pointwise evaluation of `padClass` in terms of sorted indices in class `t` and `dummy`. -/
theorem padClass_apply (s : Fin cap) :
    padClass X c dummy t s =
      if h : s.val < (Finset.univ.filter fun i ↦ c i = t).card then
        X (((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·))[s.val]'(by
          rwa [Finset.length_sort]))
      else dummy s := by
  unfold padClass
  split_ifs with h
  · have hl : s.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
      rwa [Finset.length_sort]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  · have hl : ¬ s.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
      rwa [Finset.length_sort]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hl)]

variable {d : SymmDist α} {δ : ℕ} {Dom : Set α}

private theorem padClass_separated (hc : IsSeparatedColoring d δ X c)
    (hXDom : ∀ i, X i ∈ Dom) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) (t : Fin k) :
    IsSeparated d δ (padClass X c dummy t) := by
  intro s s' hss'
  rw [padClass_apply, padClass_apply]
  split_ifs with h h'
  · have hl : s.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
      rwa [Finset.length_sort]
    have hl' : s'.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
      rwa [Finset.length_sort]
    refine hc _ _ (fun heq ↦ hss' (Fin.ext ?_)) ?_
    · exact (Finset.sort_nodup _ _).getElem_inj_iff.1 heq
    · have hm := (Finset.mem_filter.1 ((Finset.mem_sort _).1 (List.getElem_mem hl))).2
      have hm' := (Finset.mem_filter.1 ((Finset.mem_sort _).1 (List.getElem_mem hl'))).2
      exact hm.trans hm'.symm
  · exact hdumDom _ (hXDom _) s'
  · rw [d.symm]
    exact hdumDom _ (hXDom _) s
  · exact hdum s s' hss'

private theorem padClass_close_iff (hcap : (Finset.univ.filter fun i ↦ c i = t).card ≤ cap)
    {y : α} (hyDom : y ∈ Dom) (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) :
    (∃ s, d y (padClass X c dummy t s) ≤ δ) ↔ ∃ i, c i = t ∧ d y (X i) ≤ δ := by
  constructor
  · rintro ⟨s, hs⟩
    rw [padClass_apply] at hs
    split_ifs at hs with h
    · have hl : s.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
        rwa [Finset.length_sort]
      have hc := (Finset.mem_filter.1 ((Finset.mem_sort _).1 (List.getElem_mem hl))).2
      exact ⟨_, hc, hs⟩
    · have hgt := hdumDom y hyDom s
      omega
  · rintro ⟨i, hi, hd⟩
    have hmem : i ∈ (Finset.univ.filter fun j ↦ c j = t).sort (· ≤ ·) :=
      (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    obtain ⟨m, hm, hmi⟩ := List.mem_iff_getElem.1 hmem
    have hcard : m < (Finset.univ.filter fun i ↦ c i = t).card := by
      rwa [← Finset.length_sort (· ≤ ·)]
    refine ⟨⟨m, hcard.trans_le hcap⟩, ?_⟩
    rw [padClass_apply, dite_eq_left hcard, hmi]
    exact hd

private theorem decide_exists_fuzzyBit_padClass
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) {y : α} (hyDom : y ∈ Dom)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) :
    decide (∃ t, fuzzyBit d δ (padClass X c dummy t) y = true) = fuzzyBit d δ X y := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, fuzzyBit_eq_true]
  simp only [fuzzyBit_eq_true, padClass_close_iff (hcap _) hyDom hdumDom]
  exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨c i, i, rfl, h⟩⟩

variable {SV RV : Type*} (P : SharedSepFPSI α SV RV cap)

private noncomputable def idealORExec (X : Fin n → α) (c : Fin n → Fin k) (dummy : Fin cap → α)
    (y : α) : PMF (Fin k → SV × RV) :=
  piFin fun t ↦ P.run (padClass X c dummy t) y

variable {P} {y : α}

private theorem idealORExec_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hc : IsSeparatedColoring d δ X c) (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) (hyDom : y ∈ Dom) :
    (fuzzyBit d δ X y = false →
      (idealORExec P X c dummy y).toOuterMeasure {v | P.idealOROut v = true} ≤ k * εfp) ∧
    (fuzzyBit d δ X y = true →
      (idealORExec P X c dummy y).toOuterMeasure {v | P.idealOROut v = false} ≤ εfn) := by
  have hsep := padClass_separated hc hXDom hdum hdumDom
  have hor := decide_exists_fuzzyBit_padClass (X := X) hcap hyDom hdumDom
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hbt : ∀ t, fuzzyBit d δ (padClass X c dummy t) y = false :=
      fun t ↦ Bool.eq_false_iff.2 fun ht ↦
        have htrue : decide (∃ t, fuzzyBit d δ (padClass X c dummy t) y = true) = true :=
          decide_eq_true ⟨t, ht⟩
        Bool.noConfusion ((htrue.symm.trans hor).trans hb)
    have hset : {v : Fin k → SV × RV | P.idealOROut v = true} =
        ⋃ t : Fin k, (fun v ↦ v t) ⁻¹' {w | P.out w = true} := by
      ext v
      simp [SharedSepFPSI.idealOROut]
    calc (idealORExec P X c dummy y).toOuterMeasure {v | P.idealOROut v = true}
        = (idealORExec P X c dummy y).toOuterMeasure
            (⋃ t : Fin k, (fun v ↦ v t) ⁻¹' {w | P.out w = true}) := by rw [hset]
      _ ≤ ∑ t : Fin k, (idealORExec P X c dummy y).toOuterMeasure
            ((fun v ↦ v t) ⁻¹' {w | P.out w = true}) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ t : Fin k, (P.run (padClass X c dummy t) y).toOuterMeasure {w | P.out w = true} :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← PMF.toOuterMeasure_map_apply, idealORExec, piFin_map_eval]
      _ ≤ ∑ _t : Fin k, εfp := Finset.sum_le_sum fun t _ ↦ (hP _ (hsep t) y).1 (hbt t)
      _ = k * εfp := by simp
  · obtain ⟨i, hi⟩ := fuzzyBit_eq_true.1 hb
    have hbt : fuzzyBit d δ (padClass X c dummy (c i)) y = true :=
      fuzzyBit_eq_true.2 ((padClass_close_iff (hcap _) hyDom hdumDom).2 ⟨i, rfl, hi⟩)
    calc (idealORExec P X c dummy y).toOuterMeasure {v | P.idealOROut v = false}
        ≤ (idealORExec P X c dummy y).toOuterMeasure
            ((fun v ↦ v (c i)) ⁻¹' {w | P.out w = false}) :=
          MeasureTheory.measure_mono fun v hv ↦ by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, SharedSepFPSI.idealOROut,
              decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at hv ⊢
            exact hv _
      _ = (P.run (padClass X c dummy (c i)) y).toOuterMeasure {w | P.out w = false} := by
          rw [← PMF.toOuterMeasure_map_apply, idealORExec, piFin_map_eval]
      _ ≤ εfn := (hP _ (hsep _) y).2 hbt

private theorem idealORExec_idealOROut_iff_of_perfect (hP : P.Correct d δ 0 0)
    (hc : IsSeparatedColoring d δ X c) (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) (hyDom : y ∈ Dom)
    {v : Fin k → SV × RV} (hv : v ∈ (idealORExec P X c dummy y).support) :
    P.idealOROut v = true ↔ ∃ i, d y (X i) ≤ δ := by
  obtain ⟨h1, h2⟩ := idealORExec_correct hP hc hXDom hcap hdum hdumDom hyDom
  rw [← fuzzyBit_eq_true]
  cases hb : fuzzyBit d δ X y
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1
      (nonpos_iff_eq_zero.1 ((h1 hb).trans (by simp)))
    simpa using Set.disjoint_left.1 h0 hv
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (nonpos_iff_eq_zero.1 (h2 hb))
    simpa using Set.disjoint_left.1 h0 hv

private theorem idealORExec_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hc : IsSeparatedColoring d δ X c)
    (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) (hyDom : y ∈ Dom) :
    dist ((idealORExec P X c dummy y).map P.idealORReceiverView)
      ((piFin fun _ : Fin k ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤ k * ε := by
  let g : (Fin k → RV × Bool) → (Fin k → RV) × Bool :=
    fun w ↦ (fun t ↦ (w t).1, decide (∃ t, (w t).2 = true))
  have hreal : (idealORExec P X c dummy y).map P.idealORReceiverView =
      (piFin fun t ↦ (P.run (padClass X c dummy t) y).map fun v ↦ (v.2, P.out v)).map g := by
    rw [idealORExec, piFin_map, PMF.map_comp]
    rfl
  have hsim : (piFin fun _ : Fin k ↦ simR y).map (fun r ↦ (r, fuzzyBit d δ X y)) =
      (piFin fun t ↦ (simR y).map fun r ↦ (r, fuzzyBit d δ (padClass X c dummy t) y)).map g := by
    rw [piFin_map, PMF.map_comp, ← decide_exists_fuzzyBit_padClass hcap hyDom hdumDom]
    rfl
  rw [hreal, hsim, piFin_eq_pi, piFin_eq_pi]
  refine (dist_map_le _ _ g).trans ((dist_pi_le_sum _ _).trans ?_)
  calc ∑ t : Fin k, dist ((P.run (padClass X c dummy t) y).map fun v ↦ (v.2, P.out v))
        ((simR y).map fun r ↦ (r, fuzzyBit d δ (padClass X c dummy t) y))
      ≤ ∑ _t : Fin k, ε :=
        Finset.sum_le_sum fun t _ ↦ hP _ (padClass_separated hc hXDom hdum hdumDom t) y
    _ = k * ε := by simp

private theorem idealORExec_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hc : IsSeparatedColoring d δ X c)
    (hXDom : ∀ i, X i ∈ Dom) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) :
    dist ((idealORExec P X c dummy y).map SharedSepFPSI.idealORSenderView)
      (piFin fun t ↦ simS (padClass X c dummy t)) ≤ k * ε := by
  have hreal : (idealORExec P X c dummy y).map SharedSepFPSI.idealORSenderView =
      piFin fun t ↦ (P.run (padClass X c dummy t) y).map Prod.fst :=
    (piFin_map (fun t ↦ P.run (padClass X c dummy t) y) (fun _ ↦ Prod.fst)).symm
  rw [hreal, piFin_eq_pi, piFin_eq_pi]
  refine (dist_pi_le_sum _ _).trans ?_
  calc ∑ t : Fin k, dist ((P.run (padClass X c dummy t) y).map Prod.fst)
        (simS (padClass X c dummy t))
      ≤ ∑ _t : Fin k, ε :=
        Finset.sum_le_sum fun t _ ↦ hP _ (padClass_separated hc hXDom hdum hdumDom t) y
    _ = k * ε := by simp

end Lifting

/-! ### 3. Ideal-OR hybrid `ρ`-low-density lifting compiler -/

section Compiler

variable {α SV RV : Type*} {n cap ρ : ℕ} {d : SymmDist α} {δ : ℕ} {Dom : Set α}
  {X : Fin n → α} {dummy : Fin cap → α} {y : α}

/-- **Ideal-OR hybrid `ρ`-low-density lifting compiler.** Greedily colors a `ρ`-low-density
sender input into `ρ + 1` classes (`lowDensityColoring`), pads each class to public capacity `cap`
with out-of-domain separated dummies (`padClass`), and executes `ρ + 1` independent `SharedSepFPSI`
runs feeding the ideal OR functionality. -/
@[expose] noncomputable def liftSeparatedFPSI (P : SharedSepFPSI α SV RV cap) (d : SymmDist α)
    (δ ρ : ℕ) (X : Fin n → α) (dummy : Fin cap → α) (y : α) :
    PMF (Fin (ρ + 1) → SV × RV) :=
  piFin fun t ↦ P.run (padClass X (lowDensityColoring d δ ρ X) dummy t) y

variable {P : SharedSepFPSI α SV RV cap}

/-- **Correctness of `liftSeparatedFPSI`**: false positives `≤ (ρ + 1) * εfp`, false negatives
`≤ εfn`. -/
theorem liftSeparatedFPSI_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hlow : IsLowDensity d δ ρ X) (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s))
    (hyDom : y ∈ Dom) :
    (fuzzyBit d δ X y = false → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.idealOROut v = true} ≤ (ρ + 1) * εfp) ∧
    (fuzzyBit d δ X y = true → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.idealOROut v = false} ≤ εfn) := by
  have h := idealORExec_correct hP (lowDensityColoring_separated hlow) hXDom hcap hdum
    hdumDom hyDom
  push_cast at h
  exact h

/-- **Exact output of `liftSeparatedFPSI`** over a zero-error base:
`P.idealOROut v = true ↔ ∃ i, d y (X i) ≤ δ` on every supported execution. -/
theorem liftSeparatedFPSI_idealOROut_iff (hP : P.Correct d δ 0 0) (hlow : IsLowDensity d δ ρ X)
    (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s))
    (hyDom : y ∈ Dom) {v : Fin (ρ + 1) → SV × RV}
    (hv : v ∈ (liftSeparatedFPSI P d δ ρ X dummy y).support) :
    P.idealOROut v = true ↔ ∃ i, d y (X i) ≤ δ :=
  idealORExec_idealOROut_iff_of_perfect hP (lowDensityColoring_separated hlow) hXDom hcap hdum
    hdumDom hyDom hv

/-- **Sender privacy of `liftSeparatedFPSI`** in the ideal-OR hybrid model: receiver's lifted
view is `(ρ + 1) * ε`-close to a simulator seeing only `y` and `[∃ i, d y (X i) ≤ δ]`. -/
theorem liftSeparatedFPSI_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hlow : IsLowDensity d δ ρ X) (hXDom : ∀ i, X i ∈ Dom)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s))
    (hyDom : y ∈ Dom) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map P.idealORReceiverView)
      ((piFin fun _ : Fin (ρ + 1) ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤
        (ρ + 1) * ε := by
  have h := idealORExec_sender_private hP (lowDensityColoring_separated hlow) hXDom hcap hdum
    hdumDom hyDom
  push_cast at h
  exact h

/-- **Receiver privacy of `liftSeparatedFPSI`**: sender's lifted view is `(ρ + 1) * ε`-close to
the independent product of base sender simulators on the padded color classes. -/
theorem liftSeparatedFPSI_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hlow : IsLowDensity d δ ρ X)
    (hXDom : ∀ i, X i ∈ Dom) (hdum : IsSeparated d δ dummy)
    (hdumDom : ∀ z ∈ Dom, ∀ s, 2 * δ < d z (dummy s)) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map SharedSepFPSI.idealORSenderView)
      (piFin fun t ↦ simS (padClass X (lowDensityColoring d δ ρ X) dummy t)) ≤
        (ρ + 1) * ε := by
  have h := idealORExec_receiver_private (y := y) hP (lowDensityColoring_separated hlow) hXDom
    hdum hdumDom
  push_cast at h
  exact h

end Compiler

/-! ### 4. Checked non-vacuity witnesses (`idealShared` and noisy `noisyShared`) -/

section Witness

private noncomputable def idealShared {α : Type*} (d : SymmDist α) (δ cap : ℕ) :
    SharedSepFPSI α Bool Bool cap where
  run S y := (uniformOfFintype Bool).map fun s ↦ (s, xor s (fuzzyBit d δ S y))
  shareS := id
  shareR := id

private theorem idealShared_correct {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (idealShared (cap := cap) d δ).Correct d δ 0 0 := by
  intro S _ y
  refine ⟨fun hb ↦ le_of_eq ?_, fun hb ↦ le_of_eq ?_⟩ <;>
  · refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun v hv hv' ↦ ?_)
    simp only [idealShared, PMF.support_map, Set.mem_image] at hv
    obtain ⟨s, -, rfl⟩ := hv
    simp [SharedSepFPSI.out, idealShared, hb] at hv'

private def xorPerm (b : Bool) : Equiv.Perm Bool :=
  Function.Involutive.toPerm (fun s ↦ xor s b) fun s ↦ by cases s <;> cases b <;> rfl

private theorem idealShared_senderPrivate {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (idealShared (cap := cap) d δ).SenderPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  change PMF.map _ (PMF.map _ (uniformOfFintype Bool)) = PMF.map _ (uniformOfFintype Bool)
  rw [PMF.map_comp]
  generalize fuzzyBit d δ S y = b
  relabel_uniform (xorPerm b) with s
  cases s <;> cases b <;> rfl

private theorem idealShared_receiverPrivate {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (idealShared (cap := cap) d δ).ReceiverPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  simp only [idealShared, PMF.map_comp]
  exact PMF.map_id _

private noncomputable def noisyShared {α : Type*} (d : SymmDist α) (δ cap : ℕ) :
    SharedSepFPSI α (Bool × Bool) Bool cap where
  run S y := (uniformOfFintype (Fin 4)).bind fun c ↦
    (uniformOfFintype Bool).map fun s ↦
      ((s, if c = 0 then fuzzyBit d δ S y else false),
       xor s (if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y))
  shareS := Prod.fst
  shareR := id

private theorem noisyShared_correct {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (noisyShared (cap := cap) d δ).Correct d δ (1 / 4 : ℝ≥0∞) (1 / 4 : ℝ≥0∞) := by
  intro S _ y
  have hmap : ((noisyShared (cap := cap) d δ).run S y).map (noisyShared (cap := cap) d δ).out =
      (uniformOfFintype (Fin 4)).map fun c ↦
        if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y := by
    rw [show (noisyShared (cap := cap) d δ).run S y = (uniformOfFintype (Fin 4)).bind fun c ↦
        (uniformOfFintype Bool).map fun s ↦
          ((s, if c = 0 then fuzzyBit d δ S y else false),
           xor s (if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y)) from rfl,
      PMF.map_bind]
    refine congrArg _ (funext fun c ↦ ?_)
    rw [PMF.map_comp, show ((noisyShared (cap := cap) d δ).out ∘ fun s ↦
        ((s, if c = 0 then fuzzyBit d δ S y else false),
         xor s (if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y))) =
        fun _ ↦ if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y from
      funext fun s ↦ by
        cases s <;> by_cases hc : c = 0 <;> simp [SharedSepFPSI.out, noisyShared, hc]]
    exact PMF.map_const _ _
  have hle (t : Bool) (ht : t ≠ fuzzyBit d δ S y) :
      ((noisyShared (cap := cap) d δ).run S y).toOuterMeasure
        {v | (noisyShared (cap := cap) d δ).out v = t} ≤ (1 / 4 : ℝ≥0∞) := by
    classical
    change ((noisyShared (cap := cap) d δ).run S y).toOuterMeasure
      ((noisyShared (cap := cap) d δ).out ⁻¹' {t}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_map_apply,
      toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter (· ∈ (fun c : Fin 4 ↦
        if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y) ⁻¹' {t})).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({0} : Finset (Fin 4))) fun c hc ↦ ?_).trans
        (Finset.card_singleton 0).le
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
        true_and] at hc
      by_contra h0
      rw [Finset.mem_singleton] at h0
      simp only [h0, ↓reduceIte] at hc
      exact ht hc.symm
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * (Fintype.card (Fin 4) : ℝ≥0∞)⁻¹ := by gcongr
      _ = 1 / 4 := by norm_num [Fintype.card_fin]
  refine ⟨fun hf ↦ hle true (by simp [hf]), fun ht ↦ hle false (by simp [ht])⟩

private theorem fin4_dist_bind_quarter {γ : Type*} [Fintype γ]
    (f : Fin 4 → PMF γ) (q : PMF γ) (h : ∀ c ≠ (0 : Fin 4), f c = q) :
    dist ((uniformOfFintype (Fin 4)).bind f) q ≤ (1 / 4 : ℝ) := by
  refine (dist_bind_left_le _ _ _).trans ?_
  have hb (c : Fin 4) : dist (f c) q ≤ if c = 0 then (1 : ℝ) else 0 := by
    by_cases hc : c = 0
    · simpa [hc] using dist_le_one _ _
    · simp only [hc, ↓reduceIte, h c hc, dist_self, le_refl]
  have hwt (c : Fin 4) : (uniformOfFintype (Fin 4) c).toReal = (4 : ℝ)⁻¹ := by
    simp [uniformOfFintype, uniformOfFinset_apply]
  calc ∑ c : Fin 4, ((uniformOfFintype (Fin 4) c).toReal * dist (f c) q)
      = ∑ c : Fin 4, (4 : ℝ)⁻¹ * dist (f c) q := Finset.sum_congr rfl fun c _ ↦ by rw [hwt]
    _ ≤ ∑ c : Fin 4, (4 : ℝ)⁻¹ * (if c = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hb c) (by norm_num)
    _ = 1 / 4 := by simp

private theorem noisyShared_senderPrivate {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (noisyShared (cap := cap) d δ).SenderPrivate d δ (fun _ ↦ uniformOfFintype Bool)
      (1 / 4 : ℝ) := by
  intro S _ y
  rw [show (noisyShared (cap := cap) d δ).run S y = (uniformOfFintype (Fin 4)).bind fun c ↦
      (uniformOfFintype Bool).map fun s ↦
        ((s, if c = 0 then fuzzyBit d δ S y else false),
         xor s (if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y)) from rfl,
    PMF.map_bind]
  refine fin4_dist_bind_quarter _ _ fun c hc ↦ ?_
  simp only [hc, ↓reduceIte, PMF.map_comp]
  generalize fuzzyBit d δ S y = b
  relabel_uniform (xorPerm b) with s
  cases s <;> cases b <;> rfl

private theorem noisyShared_receiverPrivate {α : Type*} {d : SymmDist α} {δ cap : ℕ} :
    (noisyShared (cap := cap) d δ).ReceiverPrivate d δ
      (fun _ ↦ (uniformOfFintype Bool).map fun s ↦ (s, false)) (1 / 4 : ℝ) := by
  intro S _ y
  rw [show (noisyShared (cap := cap) d δ).run S y = (uniformOfFintype (Fin 4)).bind fun c ↦
      (uniformOfFintype Bool).map fun s ↦
        ((s, if c = 0 then fuzzyBit d δ S y else false),
         xor s (if c = 0 then !(fuzzyBit d δ S y) else fuzzyBit d δ S y)) from rfl,
    PMF.map_bind]
  refine fin4_dist_bind_quarter _ _ fun c hc ↦ ?_
  simp only [hc, ↓reduceIte, PMF.map_comp, Function.comp_def]

/-- **Non-vacuity witnesses** on `X = [0, 1, 2, 10]` (`δ = 1, ρ = 2, cap = 2`) over explicit
domain `Dom = {z : ℤ | z.natAbs ≤ 50}` with out-of-domain dummies `[100, 110]`: checks exact
ideal-OR membership and zero-distance receiver/sender privacy over `idealShared`, plus nonzero
error/leakage bounds (`3 / 4 < 1` false positive, `1 / 4` false negative, `3 / 4` sender/receiver
privacy) over `noisyShared`. -/
private example :
    let Dom : Set ℤ := {z | z.natAbs ≤ 50}
    let X : Fin 4 → ℤ := ![0, 1, 2, 10]
    let dum : Fin 2 → ℤ := ![100, 110]
    let idP := idealShared (α := ℤ) SymmDist.intAbs 1 2
    let nzP := noisyShared (α := ℤ) SymmDist.intAbs 1 2
    let col := lowDensityColoring SymmDist.intAbs 1 2 X
    ∀ y ∈ Dom,
      (∀ v ∈ (liftSeparatedFPSI idP SymmDist.intAbs 1 2 X dum y).support,
        idP.idealOROut v = true ↔ ∃ i, SymmDist.intAbs y (X i) ≤ 1) ∧
      dist ((liftSeparatedFPSI idP SymmDist.intAbs 1 2 X dum y).map idP.idealORReceiverView)
        ((piFin fun _ : Fin 3 ↦ uniformOfFintype Bool).map
          fun r ↦ (r, fuzzyBit SymmDist.intAbs 1 X y)) = 0 ∧
      dist ((liftSeparatedFPSI idP SymmDist.intAbs 1 2 X dum y).map
          SharedSepFPSI.idealORSenderView)
        (piFin fun t ↦ (fun _ ↦ uniformOfFintype Bool) (padClass X col dum t)) = 0 ∧
      (fuzzyBit SymmDist.intAbs 1 X y = false →
        (liftSeparatedFPSI nzP SymmDist.intAbs 1 2 X dum y).toOuterMeasure
          {v | nzP.idealOROut v = true} ≤ (3 : ℝ≥0∞) / 4) ∧
      (fuzzyBit SymmDist.intAbs 1 X y = true →
        (liftSeparatedFPSI nzP SymmDist.intAbs 1 2 X dum y).toOuterMeasure
          {v | nzP.idealOROut v = false} ≤ (1 : ℝ≥0∞) / 4) ∧
      dist ((liftSeparatedFPSI nzP SymmDist.intAbs 1 2 X dum y).map nzP.idealORReceiverView)
        ((piFin fun _ : Fin 3 ↦ uniformOfFintype Bool).map
          fun r ↦ (r, fuzzyBit SymmDist.intAbs 1 X y)) ≤ (3 : ℝ) / 4 ∧
      dist ((liftSeparatedFPSI nzP SymmDist.intAbs 1 2 X dum y).map
          SharedSepFPSI.idealORSenderView)
        (piFin fun _ ↦ (uniformOfFintype Bool).map fun s ↦ (s, false)) ≤ (3 : ℝ) / 4 := by
  intro Dom X dum idP nzP col y hyDom
  have hlow : IsLowDensity SymmDist.intAbs 1 2 X := isLowDensity_iff.2 (by decide)
  have hXDom : ∀ i, X i ∈ Dom := by decide
  have hcap : ∀ t, (Finset.univ.filter fun i ↦ col i = t).card ≤ 2 := by decide
  have hdum : IsSeparated SymmDist.intAbs 1 dum := fun i j hij ↦ by
    revert i j hij
    decide
  have hdumDom : ∀ z ∈ Dom, ∀ s, 2 * 1 < SymmDist.intAbs z (dum s) := by
    intro z hz s
    fin_cases s
    · change 2 * 1 < (z - 100).natAbs
      have : z.natAbs ≤ 50 := hz
      omega
    · change 2 * 1 < (z - 110).natAbs
      have : z.natAbs ≤ 50 := hz
      omega
  have hnzCorr := liftSeparatedFPSI_correct (P := nzP) (Dom := Dom) noisyShared_correct
    hlow hXDom hcap hdum hdumDom hyDom
  have hnzS := liftSeparatedFPSI_sender_private (P := nzP) (Dom := Dom)
    noisyShared_senderPrivate hlow hXDom hcap hdum hdumDom hyDom
  have hnzR := liftSeparatedFPSI_receiver_private (P := nzP) (Dom := Dom)
    noisyShared_receiverPrivate hlow hXDom hdum hdumDom (y := y)
  have hidS := liftSeparatedFPSI_sender_private (P := idP) (Dom := Dom)
    idealShared_senderPrivate hlow hXDom hcap hdum hdumDom hyDom
  have hidR := liftSeparatedFPSI_receiver_private (P := idP) (Dom := Dom)
    idealShared_receiverPrivate hlow hXDom hdum hdumDom (y := y)
  refine ⟨fun v hv ↦ liftSeparatedFPSI_idealOROut_iff (Dom := Dom) idealShared_correct
      hlow hXDom hcap hdum hdumDom hyDom hv,
    dist_le_zero.1 (by simpa using hidS), dist_le_zero.1 (by simpa using hidR),
    fun hf ↦ by
      simpa [div_eq_mul_inv, show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using hnzCorr.1 hf,
    fun ht ↦ hnzCorr.2 ht,
    (hnzS.trans (by norm_num)),
    (hnzR.trans (by norm_num))⟩

end Witness

end Cslib.Crypto.Protocols.LowDensityFPSI
