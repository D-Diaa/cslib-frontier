/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.LowDensityFPSI.ConflictColoring
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# `ρ`-Low-Density Lifting Compiler for Separated Fuzzy PSI

Formalizes the generic `ρ`-low-density lifting compiler `liftSeparatedFPSI` from Singh, Jia, and
Kate (*Fuzzy Private Set Intersection for Real-World Datasets*, IACR ePrint 2026/441): given a
secret-shared separated fuzzy PSI base `SharedSepFPSI α SV RV cap` on `cap`-point sender sets,
greedily color the `2δ`-conflict graph of a `ρ`-low-density input into `ρ + 1` separated classes,
pad each class to the fixed public capacity `cap` with out-of-range separated dummies, execute
`ρ + 1` independent base instances (`Cslib.Probability.PMF.piFin`), and combine the secret-shared
match bits via oblivious OR (`SharedSepFPSI.liftOut`).

## Main definitions

* `Cslib.Crypto.Protocols.LowDensityFPSI.SharedSepFPSI`: secret-shared separated fuzzy PSI base
  interface with `Correct`, `SenderPrivate`, `ReceiverPrivate`, and `liftOut`/`liftReceiverView`/
  `liftSenderView`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI`: the `ρ`-low-density lifting
  execution distribution built over `Cslib.Probability.PMF.piFin` and `lowDensityColoring`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.idealShared`: idealized secret-shared base protocol
  instantiating `SharedSepFPSI`.

## Main results

* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_correct`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_liftOut_iff`: false positives at most
  `(ρ + 1) * εfp`, false negatives at most `εfn`, and exact output over a zero-error base.
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_sender_private`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_receiverView_dist_le`: `(ρ + 1) * ε`
  sender privacy against a simulator given only `y` and the single OR bit (ruling out class-size
  or multiplicity leakage).
* `Cslib.Crypto.Protocols.LowDensityFPSI.liftSeparatedFPSI_receiver_private`: `(ρ + 1) * ε`
  receiver privacy.
* `Cslib.Crypto.Protocols.LowDensityFPSI.idealShared_correct`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.idealShared_senderPrivate`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.idealShared_receiverPrivate`: perfect security of
  `idealShared`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.padClass`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.padClass_apply`: deterministic capacity-padded class
  slices with `private example` checking `[0, 1, 2, 10]` (`δ = 1, ρ = 2`) over `idealShared`.

## Implementation notes

* The compiler reuses `Cslib.Probability.PMF.piFin` (`CslibFrontier.Probability.IID`) and
  `Cslib.Probability.PMF.dist_pi_le_sum` (`CslibFrontier.Probability.StatisticalDistance.Product`)
  directly via `PMF.piFin_eq_pi`.
* All correctness and privacy statements target the single shared execution distribution
  `liftSeparatedFPSI`.

## References

* S. Singh, Y. Jia, and A. Kate, *Fuzzy Private Set Intersection for Real-World Datasets*,
  Cryptology ePrint Archive, Paper 2026/441, 2026 [SinghJiaKate2026].
-/

public section

open Cslib.Probability.PMF
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.LowDensityFPSI

/-! ### 1. Secret-shared separated fuzzy PSI interface -/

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

/-- Oblivious OR output of `k` independent base instances. -/
@[expose] def liftOut {k : ℕ} (v : Fin k → SV × RV) : Bool := decide (∃ t, P.out (v t) = true)

/-- Sender's lifted view (the oblivious OR outputs only to the receiver). -/
@[expose] def liftSenderView {k : ℕ} (v : Fin k → SV × RV) : Fin k → SV := fun t ↦ (v t).1

/-- Receiver's lifted view: its per-class base views and the single OR output bit. -/
@[expose] def liftReceiverView {k : ℕ} (v : Fin k → SV × RV) : (Fin k → RV) × Bool :=
  (fun t ↦ (v t).2, P.liftOut v)

end SharedSepFPSI

/-! ### 2. Padded class execution and `ρ`-lifting compiler -/

section Lifting

variable {α : Type*} {n cap k : ℕ}

/-- Deterministic capacity-padded sender slice for color class `t` using sorted class indices and
separated dummy padding beyond class size. -/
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

variable {d : SymmDist α} {δ : ℕ}

private theorem padClass_separated (hc : IsSeparatedColoring d δ X c)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (t : Fin k) :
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
  · rw [d.symm]
    exact hdumX s' _
  · exact hdumX s _
  · exact hdum s s' hss'

private theorem padClass_close_iff (hcap : (Finset.univ.filter fun i ↦ c i = t).card ≤ cap)
    {y : α} (hy : ∀ s, δ < d y (dummy s)) :
    (∃ s, d y (padClass X c dummy t s) ≤ δ) ↔ ∃ i, c i = t ∧ d y (X i) ≤ δ := by
  constructor
  · rintro ⟨s, hs⟩
    rw [padClass_apply] at hs
    split_ifs at hs with h
    · have hl : s.val < ((Finset.univ.filter fun i ↦ c i = t).sort (· ≤ ·)).length := by
        rwa [Finset.length_sort]
      have hc := (Finset.mem_filter.1 ((Finset.mem_sort _).1 (List.getElem_mem hl))).2
      exact ⟨_, hc, hs⟩
    · exact absurd hs (not_le.2 (hy s))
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
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) {y : α}
    (hy : ∀ s, δ < d y (dummy s)) :
    decide (∃ t, fuzzyBit d δ (padClass X c dummy t) y = true) = fuzzyBit d δ X y := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, fuzzyBit_eq_true]
  simp only [fuzzyBit_eq_true, padClass_close_iff (hcap _) hy]
  exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨c i, i, rfl, h⟩⟩

variable {SV RV : Type*} (P : SharedSepFPSI α SV RV cap)

private noncomputable def liftExec (X : Fin n → α) (c : Fin n → Fin k) (dummy : Fin cap → α)
    (y : α) : PMF (Fin k → SV × RV) :=
  piFin fun t ↦ P.run (padClass X c dummy t) y

variable {P} {y : α}

private theorem liftExec_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s)) :
    (fuzzyBit d δ X y = false →
      (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = true} ≤ k * εfp) ∧
    (fuzzyBit d δ X y = true →
      (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = false} ≤ εfn) := by
  have hsep := padClass_separated hc hdum hdumX
  have hor := decide_exists_fuzzyBit_padClass (X := X) hcap hy
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hbt : ∀ t, fuzzyBit d δ (padClass X c dummy t) y = false :=
      fun t ↦ Bool.eq_false_iff.2 fun ht ↦
        have htrue : decide (∃ t, fuzzyBit d δ (padClass X c dummy t) y = true) = true :=
          decide_eq_true ⟨t, ht⟩
        Bool.noConfusion ((htrue.symm.trans hor).trans hb)
    have hset : {v : Fin k → SV × RV | P.liftOut v = true} =
        ⋃ t : Fin k, (fun v ↦ v t) ⁻¹' {w | P.out w = true} := by
      ext v
      simp [SharedSepFPSI.liftOut]
    calc (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = true}
        = (liftExec P X c dummy y).toOuterMeasure
            (⋃ t : Fin k, (fun v ↦ v t) ⁻¹' {w | P.out w = true}) := by rw [hset]
      _ ≤ ∑ t : Fin k,
            (liftExec P X c dummy y).toOuterMeasure ((fun v ↦ v t) ⁻¹' {w | P.out w = true}) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ t : Fin k, (P.run (padClass X c dummy t) y).toOuterMeasure {w | P.out w = true} :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← PMF.toOuterMeasure_map_apply, liftExec, piFin_map_eval]
      _ ≤ ∑ _t : Fin k, εfp := Finset.sum_le_sum fun t _ ↦ (hP _ (hsep t) y).1 (hbt t)
      _ = k * εfp := by simp
  · obtain ⟨i, hi⟩ := fuzzyBit_eq_true.1 hb
    have hbt : fuzzyBit d δ (padClass X c dummy (c i)) y = true :=
      fuzzyBit_eq_true.2 ((padClass_close_iff (hcap _) hy).2 ⟨i, rfl, hi⟩)
    calc (liftExec P X c dummy y).toOuterMeasure {v | P.liftOut v = false}
        ≤ (liftExec P X c dummy y).toOuterMeasure
            ((fun v ↦ v (c i)) ⁻¹' {w | P.out w = false}) :=
          MeasureTheory.measure_mono fun v hv ↦ by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, SharedSepFPSI.liftOut,
              decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at hv ⊢
            exact hv _
      _ = (P.run (padClass X c dummy (c i)) y).toOuterMeasure {w | P.out w = false} := by
          rw [← PMF.toOuterMeasure_map_apply, liftExec, piFin_map_eval]
      _ ≤ εfn := (hP _ (hsep _) y).2 hbt

private theorem liftExec_liftOut_iff_of_perfect (hP : P.Correct d δ 0 0)
    (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s))
    {v : Fin k → SV × RV} (hv : v ∈ (liftExec P X c dummy y).support) :
    P.liftOut v = true ↔ ∃ i, d y (X i) ≤ δ := by
  obtain ⟨h1, h2⟩ := liftExec_correct hP hc hcap hdum hdumX hy
  rw [← fuzzyBit_eq_true]
  cases hb : fuzzyBit d δ X y
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1
      (nonpos_iff_eq_zero.1 ((h1 hb).trans (by simp)))
    simpa using Set.disjoint_left.1 h0 hv
  · have h0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (nonpos_iff_eq_zero.1 (h2 hb))
    simpa using Set.disjoint_left.1 h0 hv

private theorem liftExec_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hc : IsSeparatedColoring d δ X c)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ c i = t).card ≤ cap) (hdum : IsSeparated d δ dummy)
    (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) (hy : ∀ s, δ < d y (dummy s)) :
    dist ((liftExec P X c dummy y).map P.liftReceiverView)
      ((piFin fun _ : Fin k ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤ k * ε := by
  let g : (Fin k → RV × Bool) → (Fin k → RV) × Bool :=
    fun w ↦ (fun t ↦ (w t).1, decide (∃ t, (w t).2 = true))
  have hreal : (liftExec P X c dummy y).map P.liftReceiverView =
      (piFin fun t ↦ (P.run (padClass X c dummy t) y).map fun v ↦ (v.2, P.out v)).map g := by
    rw [liftExec, piFin_map, PMF.map_comp]
    rfl
  have hsim : (piFin fun _ : Fin k ↦ simR y).map (fun r ↦ (r, fuzzyBit d δ X y)) =
      (piFin fun t ↦ (simR y).map fun r ↦ (r, fuzzyBit d δ (padClass X c dummy t) y)).map g := by
    rw [piFin_map, PMF.map_comp, ← decide_exists_fuzzyBit_padClass hcap hy]
    rfl
  rw [hreal, hsim, piFin_eq_pi, piFin_eq_pi]
  refine (dist_map_le _ _ g).trans ((dist_pi_le_sum _ _).trans ?_)
  calc ∑ t : Fin k, dist ((P.run (padClass X c dummy t) y).map fun v ↦ (v.2, P.out v))
        ((simR y).map fun r ↦ (r, fuzzyBit d δ (padClass X c dummy t) y))
      ≤ ∑ _t : Fin k, ε := Finset.sum_le_sum fun t _ ↦ hP _ (padClass_separated hc hdum hdumX t) y
    _ = k * ε := by simp

private theorem liftExec_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hc : IsSeparatedColoring d δ X c)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) :
    dist ((liftExec P X c dummy y).map SharedSepFPSI.liftSenderView)
      (piFin fun t ↦ simS (padClass X c dummy t)) ≤ k * ε := by
  have hreal : (liftExec P X c dummy y).map SharedSepFPSI.liftSenderView =
      piFin fun t ↦ (P.run (padClass X c dummy t) y).map Prod.fst :=
    (piFin_map (fun t ↦ P.run (padClass X c dummy t) y) (fun _ ↦ Prod.fst)).symm
  rw [hreal, piFin_eq_pi, piFin_eq_pi]
  refine (dist_pi_le_sum _ _).trans ?_
  calc ∑ t : Fin k, dist ((P.run (padClass X c dummy t) y).map Prod.fst)
        (simS (padClass X c dummy t))
      ≤ ∑ _t : Fin k, ε := Finset.sum_le_sum fun t _ ↦ hP _ (padClass_separated hc hdum hdumX t) y
    _ = k * ε := by simp

end Lifting

/-! ### 3. The SJK '26 `ρ`-lifting compiler -/

section Compiler

variable {α SV RV : Type*} {n cap ρ : ℕ} {d : SymmDist α} {δ : ℕ} {X : Fin n → α}
  {dummy : Fin cap → α} {y : α}

/-- **SJK '26 `ρ`-lifting compiler.** Greedily colors a `ρ`-low-density sender input into `ρ + 1`
classes (`lowDensityColoring`), pads each class to public capacity `cap` with separated dummies,
and combines `ρ + 1` independent `SharedSepFPSI` runs via oblivious OR. -/
noncomputable def liftSeparatedFPSI (P : SharedSepFPSI α SV RV cap) (d : SymmDist α) (δ ρ : ℕ)
    (X : Fin n → α) (dummy : Fin cap → α) (y : α) : PMF (Fin (ρ + 1) → SV × RV) :=
  liftExec P X (lowDensityColoring d δ ρ X) dummy y

variable {P : SharedSepFPSI α SV RV cap}

/-- **Correctness of `liftSeparatedFPSI`**: false positives `≤ (ρ + 1) * εfp`, false negatives
`≤ εfn`. -/
theorem liftSeparatedFPSI_correct {εfp εfn : ℝ≥0∞} (hP : P.Correct d δ εfp εfn)
    (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) :
    (fuzzyBit d δ X y = false → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.liftOut v = true} ≤ (ρ + 1) * εfp) ∧
    (fuzzyBit d δ X y = true → (liftSeparatedFPSI P d δ ρ X dummy y).toOuterMeasure
      {v | P.liftOut v = false} ≤ εfn) := by
  have h := liftExec_correct hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy
  push_cast at h
  exact h

/-- **Exact output of `liftSeparatedFPSI`** over a zero-error base:
`P.liftOut v = true ↔ ∃ i, d y (X i) ≤ δ` on every supported execution. -/
theorem liftSeparatedFPSI_liftOut_iff (hP : P.Correct d δ 0 0) (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) {v : Fin (ρ + 1) → SV × RV}
    (hv : v ∈ (liftSeparatedFPSI P d δ ρ X dummy y).support) :
    P.liftOut v = true ↔ ∃ i, d y (X i) ≤ δ :=
  liftExec_liftOut_iff_of_perfect hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy hv

/-- **Sender privacy of `liftSeparatedFPSI`**: receiver's lifted view is `(ρ + 1) * ε`-close to
a simulator seeing only `y` and `[∃ i, d y (X i) ≤ δ]`. -/
theorem liftSeparatedFPSI_sender_private [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s)) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map P.liftReceiverView)
      ((piFin fun _ : Fin (ρ + 1) ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y)) ≤
        (ρ + 1) * ε := by
  have h := liftExec_sender_private hP (lowDensityColoring_separated hlow) hcap hdum hdumX hy
  push_cast at h
  exact h

/-- **No multiplicity or class-size leakage**: two `ρ`-low-density sender inputs with identical
ideal match bit at `y` induce receiver views within `2 * ((ρ + 1) * ε)` statistical distance. -/
theorem liftSeparatedFPSI_receiverView_dist_le [Fintype RV] {simR : α → PMF RV} {ε : ℝ}
    (hP : P.SenderPrivate d δ simR ε) (hlow : IsLowDensity d δ ρ X)
    (hcap : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X i = t).card ≤ cap)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i))
    (hy : ∀ s, δ < d y (dummy s))
    {n' : ℕ} {X' : Fin n' → α} {dummy' : Fin cap → α} (hlow' : IsLowDensity d δ ρ X')
    (hcap' : ∀ t, (Finset.univ.filter fun i ↦ lowDensityColoring d δ ρ X' i = t).card ≤ cap)
    (hdum' : IsSeparated d δ dummy') (hdumX' : ∀ s i, 2 * δ < d (dummy' s) (X' i))
    (hy' : ∀ s, δ < d y (dummy' s)) (hbit : fuzzyBit d δ X y = fuzzyBit d δ X' y) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map P.liftReceiverView)
      ((liftSeparatedFPSI P d δ ρ X' dummy' y).map P.liftReceiverView) ≤ 2 * ((ρ + 1) * ε) := by
  have h1 := liftSeparatedFPSI_sender_private hP hlow hcap hdum hdumX hy
  have h2 := liftSeparatedFPSI_sender_private hP hlow' hcap' hdum' hdumX' hy'
  rw [← hbit] at h2
  rw [two_mul]
  exact (dist_triangle_right ((liftSeparatedFPSI P d δ ρ X dummy y).map P.liftReceiverView)
    ((liftSeparatedFPSI P d δ ρ X' dummy' y).map P.liftReceiverView)
    ((piFin fun _ : Fin (ρ + 1) ↦ simR y).map fun r ↦ (r, fuzzyBit d δ X y))).trans
    (add_le_add h1 h2)

/-- **Receiver privacy of `liftSeparatedFPSI`**: sender's lifted view is `(ρ + 1) * ε`-close to
the independent product of base sender simulators on the padded color classes. -/
theorem liftSeparatedFPSI_receiver_private [Fintype SV] {simS : (Fin cap → α) → PMF SV} {ε : ℝ}
    (hP : P.ReceiverPrivate d δ simS ε) (hlow : IsLowDensity d δ ρ X)
    (hdum : IsSeparated d δ dummy) (hdumX : ∀ s i, 2 * δ < d (dummy s) (X i)) :
    dist ((liftSeparatedFPSI P d δ ρ X dummy y).map SharedSepFPSI.liftSenderView)
      (piFin fun t ↦ simS (padClass X (lowDensityColoring d δ ρ X) dummy t)) ≤
        (ρ + 1) * ε := by
  have h := liftExec_receiver_private (y := y) hP (lowDensityColoring_separated hlow) hdum hdumX
  push_cast at h
  exact h

end Compiler

/-! ### 4. Ideal secret-shared base protocol and concrete witness -/

section IdealBase

variable {α : Type*}

/-- Ideal secret-shared separated fuzzy PSI: sender holds a uniform bit `s` and receiver holds
`s ⊕ [∃ k, d y (S k) ≤ δ]`. -/
@[expose] noncomputable def idealShared (d : SymmDist α) (δ cap : ℕ) :
    SharedSepFPSI α Bool Bool cap where
  run S y := (uniformOfFintype Bool).map fun s ↦ (s, xor s (fuzzyBit d δ S y))
  shareS := id
  shareR := id

private theorem map_xor_uniform (b : Bool) :
    (uniformOfFintype Bool).map (fun s ↦ xor s b) = uniformOfFintype Bool := by
  cases b
  · simp only [Bool.xor_false]
    exact PMF.map_id _
  · ext x
    cases x <;> simp [PMF.map_apply, uniformOfFintype_apply]

variable {d : SymmDist α} {δ cap : ℕ}

/-- `idealShared` is perfectly correct. -/
theorem idealShared_correct : (idealShared (cap := cap) d δ).Correct d δ 0 0 := by
  intro S _ y
  refine ⟨fun hb ↦ le_of_eq ?_, fun hb ↦ le_of_eq ?_⟩ <;>
  · refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun v hv hv' ↦ ?_)
    simp only [idealShared, PMF.support_map, Set.mem_image] at hv
    obtain ⟨s, -, rfl⟩ := hv
    simp [SharedSepFPSI.out, idealShared, hb] at hv'

/-- `idealShared` is perfectly sender-private (uniform receiver simulator). -/
theorem idealShared_senderPrivate :
    (idealShared (cap := cap) d δ).SenderPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  change PMF.map _ (PMF.map _ (uniformOfFintype Bool)) = _
  generalize fuzzyBit d δ S y = b
  have hf : (fun v : Bool × Bool ↦ (v.2, (idealShared (cap := cap) d δ).out v)) ∘
      (fun s ↦ (s, xor s b)) = (fun r ↦ (r, b)) ∘ (fun s ↦ xor s b) := by
    funext s
    cases s <;> cases b <;> rfl
  rw [PMF.map_comp, hf, ← PMF.map_comp, map_xor_uniform]

/-- `idealShared` is perfectly receiver-private (uniform sender simulator). -/
theorem idealShared_receiverPrivate :
    (idealShared (cap := cap) d δ).ReceiverPrivate d δ (fun _ ↦ uniformOfFintype Bool) 0 := by
  intro S _ y
  refine le_of_eq (dist_eq_zero.2 ?_)
  simp only [idealShared, PMF.map_comp]
  exact PMF.map_id _

end IdealBase

/-- **Non-vacuity witness** on `X = [0, 1, 2, 10]` (`δ = 1, ρ = 2, cap = 2`) with dummies
`[100, 110]`: instantiating `liftSeparatedFPSI` with `idealShared` yields exact fuzzy membership
and a zero-distance simulatable receiver view for all `|y| ≤ 50`, alongside `[0, 1, 2, 0]` coloring
and both non-disjointness failure boundaries. -/
private example :
    IsLowDensity SymmDist.intAbs 1 2 ![0, 1, 2, 10] ∧
    (conflictGraph SymmDist.intAbs 1 ![0, 1, 2, 10]).IsNClique 3 {0, 1, 2} ∧
    lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] = ![0, 1, 2, 0] ∧
    IsSeparatedColoring SymmDist.intAbs 1 ![0, 1, 2, 10]
      (lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10]) ∧
    (¬ ∃ c : Fin 4 → Fin 2, IsSeparatedColoring SymmDist.intAbs 1 ![0, 1, 2, 10] c) ∧
    gridCell 1 0 = gridCell 1 1 ∧
    fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} ∧
    matchCount SymmDist.intAbs 1 ![0, 1] 0 = 2 ∧ matchCount SymmDist.intAbs 1 ![0, 10] 0 = 1 ∧
    ∀ y : ℤ, y.natAbs ≤ 50 →
      (∀ v ∈ (liftSeparatedFPSI (idealShared SymmDist.intAbs 1 2) SymmDist.intAbs 1 2
          ![0, 1, 2, 10] ![100, 110] y).support,
        (idealShared SymmDist.intAbs 1 2).liftOut v = true ↔
          ∃ i, SymmDist.intAbs y (![0, 1, 2, 10] i) ≤ 1) ∧
      (liftSeparatedFPSI (idealShared SymmDist.intAbs 1 2) SymmDist.intAbs 1 2
          ![0, 1, 2, 10] ![100, 110] y).map (idealShared SymmDist.intAbs 1 2).liftReceiverView =
        (piFin fun _ : Fin 3 ↦ uniformOfFintype Bool).map
          fun r ↦ (r, fuzzyBit SymmDist.intAbs 1 ![0, 1, 2, 10] y) := by
  have hlow : IsLowDensity SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] :=
    isLowDensity_iff.2 (by decide)
  have hclq : (conflictGraph SymmDist.intAbs 1 ![(0 : ℤ), 1, 2, 10]).IsNClique 3 {0, 1, 2} := by
    decide
  have hcap : ∀ t, (Finset.univ.filter fun i ↦
      lowDensityColoring SymmDist.intAbs 1 2 ![(0 : ℤ), 1, 2, 10] i = t).card ≤ 2 := by decide
  have hdum : IsSeparated SymmDist.intAbs 1 ![(100 : ℤ), 110] := fun i j hij ↦ by
    revert i j hij
    decide
  have hdumX : ∀ s i, 2 * 1 < SymmDist.intAbs (![(100 : ℤ), 110] s) (![0, 1, 2, 10] i) := by
    decide
  refine ⟨hlow, hclq, by decide, lowDensityColoring_separated hlow,
    chromatic_lower_bound_clique hclq, by decide, by decide, by decide, by decide,
    fun y hy ↦ ?_⟩
  have hyd : ∀ s, 1 < SymmDist.intAbs y (![(100 : ℤ), 110] s) := by
    intro s
    fin_cases s <;> simp [SymmDist.intAbs_apply] <;> omega
  refine ⟨fun v hv ↦ liftSeparatedFPSI_liftOut_iff idealShared_correct hlow hcap hdum hdumX hyd hv,
    dist_le_zero.1 ?_⟩
  have h := liftSeparatedFPSI_sender_private idealShared_senderPrivate hlow hcap hdum hdumX hyd
  simpa using h

end Cslib.Crypto.Protocols.LowDensityFPSI
