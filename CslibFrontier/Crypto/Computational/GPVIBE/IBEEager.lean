/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GPVIBE.IBESlot

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# GPV '08 IBE Trapdoor-Free Simulator and LWE Reduction (`GamePreSlot Unif → LWE`)

This module defines the eager non-target simulator (`GPVIBESimCache`, `gpvIBESimHandler1PMF`,
`gpvIBESimHandler2PMF`) and the explicit `(m + 1)`-sample Decision-LWE distinguisher
`gpvIBELWEAdv` for the Gentry–Peikert–Vaikuntanathan Dual-Regev IBE scheme
([GentryPeikertVaikuntanathan2008], Section 7.2), proving that the bit-guessing advantage of
`gpvIBEGamePreSlot` with uniform target digests is at most `2 * gpvIBELWEProb η q_1 D adv`.

Machine-level PPT realization is deferred alongside #6861, #1213, and #640.

## Main definitions

* `GPVIBESimCache`: simulator cache mapping each queried identity to `(H(id), Option (sk_id))`,
  with `none` for the guessed target slot.
* `gpvIBELWEAdv`: direct `(m + 1)`-sample Decision-LWE distinguisher taking a challenge matrix
  `M ∈ ℤ_{2^w}^{(m + 1) × (n + 1)}` and outputting `guess ^^ bit`.
* `gpvIBELWEProb`: concrete `(m + 1)`-sample Decision-LWE distinguishing advantage of
  `gpvIBELWEAdv`.

## Main results

* `gpvIBE_preSlot_unif_to_lwe_le`: reduces the advantage of `gpvIBEGamePreSlot` with uniform
  target digests to `2 * gpvIBELWEProb η q_1 D adv`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*, STOC 2008, Section 7.2][GentryPeikertVaikuntanathan2008].
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVSignature
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Simulator Cache and PMF Handlers -/

/-- Simulator cache mapping each queried identity to `(H(id), Option (sk_id))`, with `none` for
the guessed target slot. -/
abbrev GPVIBESimCache (n m w : ℕ) (ID : Type) :=
  List (ID × ((Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)))

section EagerSim

variable {n m w η q_1 q_2 : ℕ} {ID : Type} [DecidableEq ID]

private noncomputable def gpvExpandSimCache (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool) :
    List (ID × (Fin n → ZMod (2 ^ w))) → PMF (GPVIBESimCache n m w ID)
  | [] => PMF.pure []
  | (id, u) :: tl =>
    if isTarget id tl.length then
      (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, none)) :: c'
    else
      match kCache.lookup id with
      | some e => (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, some e)) :: c'
      | none => (gpvCondPre D A u).bind fun e =>
          (gpvExpandSimCache D A kCache isTarget tl).map fun c' => (id, (u, some e)) :: c'

private theorem gpvExpandSimCache_props (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    (hCache : List (ID × (Fin n → ZMod (2 ^ w))))
    {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    c'.map Prod.fst = hCache.map Prod.fst ∧
    c'.length = hCache.length ∧
    ∀ id, (c'.lookup id).map Prod.fst = hCache.lookup id := by
  induction hCache generalizing c' with
  | nil =>
    supp_cases hc' [gpvExpandSimCache]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    have hcons : ∃ opt tl', tl' ∈ (gpvExpandSimCache D A kCache isTarget tl).support ∧
        c' = (k, (u, opt)) :: tl' := by
      dsimp only [gpvExpandSimCache] at hc'
      split_ifs at hc'
      · supp_cases hc' with ⟨tl', htl', rfl⟩
        exact ⟨none, tl', htl', rfl⟩
      · cases hkl : kCache.lookup k <;> rw [hkl] at hc'
        · supp_cases hc' with ⟨e, -, tl', htl', rfl⟩
          exact ⟨some e, tl', htl', rfl⟩
        · supp_cases hc' with ⟨tl', htl', rfl⟩
          exact ⟨some _, tl', htl', rfl⟩
    obtain ⟨opt, tl', htl', rfl⟩ := hcons
    obtain ⟨hmap, hlen, hlook⟩ := ih htl'
    refine ⟨by simp [hmap], by simp [hlen], fun id => ?_⟩
    simp only [List.lookup_cons]
    cases (id == k) <;> [exact hlook id; rfl]

private theorem gpvExpandSimCache_cons_kCache_not_mem (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} (hnot : id ∉ hCache.map Prod.fst)
    (e : Fin m → ℤ) :
    gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache =
      gpvExpandSimCache D A kCache isTarget hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [gpvExpandSimCache, List.lookup_cons, beq_false_of_ne (Ne.symm hnot.1), ih hnot.2]

private theorem gpvExpandSimCache_extract_pullout (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hCache.map Prod.fst).Nodup) {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) (hkl : kCache.lookup id = none)
    (hnotT : ∀ pref suff, hCache = pref ++ (id, u) :: suff → isTarget id suff.length = false) :
    (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kCache) isTarget hCache).map (e, ·)) =
      (gpvExpandSimCache D A kCache isTarget hCache).map fun c' =>
        (match c'.lookup id with | some (_, some e) => e | _ => 0, c') := by
  induction hCache with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons] at hlook
    cases hbeq : (id == k)
    · rw [hbeq] at hlook
      have hne : id ≠ k := by simpa using hbeq
      have hih := ih hnd.2 hlook (fun pref suff heq => hnotT ((k, u₀) :: pref) suff (by simp [heq]))
      have hstep (f : GPVIBESimCache n m w ID → GPVIBESimCache n m w ID)
          (hf : ∀ c', (f c').lookup id = c'.lookup id) :
          (gpvCondPre D A u).bind (fun e =>
            ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map f).map (e, ·)) =
          ((gpvExpandSimCache D A kCache isTarget tl).map f).map fun c' =>
            (match c'.lookup id with | some (_, some e) => e | _ => 0, c') := by
        have h1 : (gpvCondPre D A u).bind (fun e =>
            ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map f).map (e, ·)) =
            ((gpvCondPre D A u).bind fun e =>
              (gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map (e, ·)).map
              (Prod.map _root_.id f) := by
          simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [h1, hih, PMF.map_comp, PMF.map_comp]
        congr 1
        funext c'
        simp [hf c']
      simp only [gpvExpandSimCache, List.lookup_cons, beq_false_of_ne (Ne.symm hne)]
      split_ifs with ht
      · exact hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
      · cases kCache.lookup k with
        | some e₀ => exact hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
        | none =>
          have hcomm : (gpvCondPre D A u).bind (fun e =>
              ((gpvCondPre D A u₀).bind fun e₀ =>
                (gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map
                  fun c' => (k, (u₀, some e₀)) :: c').map (e, ·)) =
              (gpvCondPre D A u₀).bind fun e₀ => (gpvCondPre D A u).bind fun e =>
                ((gpvExpandSimCache D A ((id, e) :: kCache) isTarget tl).map
                  fun c' => (k, (u₀, some e₀)) :: c').map (e, ·) := by
            simp only [PMF.map_bind]
            rw [PMF.bind_comm]
          rw [hcomm, PMF.map_bind]
          refine PMF.bind_congr_on_support _ _ _ fun e₀ _ =>
            hstep _ (fun c' => by simp [List.lookup_cons, hbeq])
    · rw [hbeq] at hlook
      have rfl_k : id = k := eq_of_beq hbeq
      have rfl_u : u₀ = u := Option.some.inj hlook
      subst rfl_k
      subst rfl_u
      simp only [gpvExpandSimCache, hnotT [] tl rfl, Bool.false_eq_true, ↓reduceIte, hkl,
        List.lookup_cons, beq_self_eq_true, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun e _ => ?_
      rw [gpvExpandSimCache_cons_kCache_not_mem D A kCache isTarget hnd.1 e]

private theorem gpvExpandSimCache_lookup_spec (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (kCache : List (ID × (Fin m → ℤ))) (isTarget : ID → ℕ → Bool)
    {hCache : List (ID × (Fin n → ZMod (2 ^ w)))} {id : ID} {u : Fin n → ZMod (2 ^ w)}
    (hlook : hCache.lookup id = some u) {c' : GPVIBESimCache n m w ID}
    (hc' : c' ∈ (gpvExpandSimCache D A kCache isTarget hCache).support) :
    ∃ pref suff, hCache = pref ++ (id, u) :: suff ∧
      (isTarget id suff.length = true → c'.lookup id = some (u, none)) ∧
      (isTarget id suff.length = false →
        (∀ e, kCache.lookup id = some e → c'.lookup id = some (u, some e)) ∧
        (∃ e, c'.lookup id = some (u, some e))) := by
  induction hCache generalizing c' with
  | nil => cases hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀⟩
    simp only [List.lookup_cons] at hlook
    cases hbeq : (id == k)
    · rw [hbeq] at hlook
      have hstep : ∃ opt tl', tl' ∈ (gpvExpandSimCache D A kCache isTarget tl).support ∧
          c' = (k, (u₀, opt)) :: tl' := by
        dsimp only [gpvExpandSimCache] at hc'
        split_ifs at hc'
        · supp_cases hc' with ⟨tl', htl', rfl⟩
          exact ⟨none, tl', htl', rfl⟩
        · cases hkl : kCache.lookup k <;> rw [hkl] at hc'
          · supp_cases hc' with ⟨e, -, tl', htl', rfl⟩
            exact ⟨some e, tl', htl', rfl⟩
          · supp_cases hc' with ⟨tl', htl', rfl⟩
            exact ⟨some _, tl', htl', rfl⟩
      obtain ⟨opt, tl', htl', rfl⟩ := hstep
      obtain ⟨pref, suff, htl_eq, ht, hf⟩ := ih hlook htl'
      exact ⟨(k, u₀) :: pref, suff, by simp [htl_eq],
        fun h => by simp [List.lookup_cons, hbeq, ht h],
        fun h => ⟨fun e he => by simp [List.lookup_cons, hbeq, (hf h).1 e he],
          by obtain ⟨e, he⟩ := (hf h).2; exact ⟨e, by simp [List.lookup_cons, hbeq, he]⟩⟩⟩
    · rw [hbeq] at hlook
      have rfl_k : id = k := eq_of_beq hbeq
      have rfl_u : u₀ = u := Option.some.inj hlook
      subst rfl_k
      subst rfl_u
      refine ⟨[], tl, rfl, fun ht => ?_, fun hf => ?_⟩
      · simp only [gpvExpandSimCache, ht, ↓reduceIte] at hc'
        supp_cases hc' with ⟨tl', -, rfl⟩
        simp
      · simp only [gpvExpandSimCache, hf, Bool.false_eq_true, ↓reduceIte] at hc'
        cases hkl : kCache.lookup id with
        | some e₀ =>
          rw [hkl] at hc'
          supp_cases hc' with ⟨tl', -, rfl⟩
          exact ⟨fun e he => by rw [Option.some.inj he]; simp, ⟨e₀, by simp⟩⟩
        | none =>
          rw [hkl] at hc'
          supp_cases hc' with ⟨e₀, -, tl', -, rfl⟩
          exact ⟨fun _ he => (by cases he), ⟨e₀, by simp⟩⟩

private theorem gpvExpandSimCache_congr (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (kCache : List (ID × (Fin m → ℤ)))
    {t₁ t₂ : ID → ℕ → Bool} {hCache : List (ID × (Fin n → ZMod (2 ^ w)))}
    (heq : ∀ pref id u suff, hCache = pref ++ (id, u) :: suff →
      t₁ id suff.length = t₂ id suff.length) :
    gpvExpandSimCache D A kCache t₁ hCache = gpvExpandSimCache D A kCache t₂ hCache := by
  induction hCache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    have hhd := heq [] k u tl rfl
    have htl := ih fun pref id u' suff h => heq ((k, u) :: pref) id u' suff (by simp [h])
    simp only [gpvExpandSimCache, hhd, htl]

/-- Stage-1 trapdoor-free `PMF` simulator handler embedding `uStar` at slot `iStar`. -/
@[expose] noncomputable def gpvIBESimHandler1PMF (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uStar : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none =>
      if cache.length = iStar.val then PMF.pure (uStar, ((id, (uStar, none)) :: cache, aborted))
      else D.map fun e => (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (_, some e) => PMF.pure (e, (cache, aborted))
    | some (_, none) => PMF.pure (0, (cache, true))
    | none =>
      if cache.length = iStar.val then PMF.pure (0, ((id, (uStar, none)) :: cache, true))
      else D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

/-- Stage-2 trapdoor-free `PMF` simulator handler aborting on `Extract(idStar)`. -/
@[expose] noncomputable def gpvIBESimHandler2PMF (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID) :
    (q : ID ⊕ ID) → StateT (GPVIBESimCache n m w ID × Bool) PMF (GPVIBEOracleSpec n m w ID q)
  | .inr id => fun (cache, aborted) =>
    match cache.lookup id with
    | some (u, _) => PMF.pure (u, (cache, aborted))
    | none => D.map fun e =>
      (gpvSyndromeOf A e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))
  | .inl id => fun (cache, aborted) =>
    if id = idStar then PMF.pure (0, (cache, true))
    else match cache.lookup id with
      | some (_, some e) => PMF.pure (e, (cache, aborted))
      | some (_, none) => PMF.pure (0, (cache, true))
      | none => D.map fun e => (e, ((id, (gpvSyndromeOf A e, some e)) :: cache, aborted))

private theorem gpvIsTargetKey_eq_suff {hC : List (ID × (Fin n → ZMod (2 ^ w)))}
    (hnd : (hC.map Prod.fst).Nodup) (iStar : Fin (q_1 + 1)) {id u pref suff}
    (heq : hC = pref ++ (id, u) :: suff) :
    gpvIsTargetKey hC iStar id = decide (suff.length = iStar.val) := by
  unfold gpvIsTargetKey
  have hrev : hC.reverse = suff.reverse ++ (id, u) :: pref.reverse := by
    simp [heq, List.reverse_append]
  have hlen_c : hC.length = pref.length + 1 + suff.length := by simp [heq]; omega
  by_cases hlt : iStar.val < hC.length
  · rw [dite_eq_left hlt]
    by_cases hsf : suff.length = iStar.val
    · have hget : (hC.reverse[iStar.val]'(by simpa using hlt)).1 = id := by simp [hrev, ← hsf]
      simp only [decide_eq_true hget, decide_eq_true hsf]
    · have hne : (hC.reverse[iStar.val]'(by simpa using hlt)).1 ≠ id := by
        intro hid_eq
        have hrev_nd : (hC.map Prod.fst).reverse.Nodup := List.nodup_reverse.mpr hnd
        have h1' : (hC.reverse.map Prod.fst)[iStar.val]'(by simp [hlt]) = id := by
          rw [List.getElem_map]; exact hid_eq
        have hidx1 : (hC.map Prod.fst).reverse[iStar.val]'(by simp [hlt]) = id := by
          simpa only [List.map_reverse] using h1'
        have h2' : (hC.reverse.map Prod.fst)[suff.length]'(by simp [hlen_c]) = id := by
          rw [List.getElem_map]; simp [hrev]
        have hidx2 : (hC.map Prod.fst).reverse[suff.length]'(by simp [hlen_c]) = id := by
          simpa only [List.map_reverse] using h2'
        exact hsf ((List.Nodup.getElem_inj_iff hrev_nd).mp (hidx1.trans hidx2.symm)).symm
      simp only [decide_eq_false hne, decide_eq_false hsf]
  · rw [dite_eq_right hlt]
    simp [show suff.length ≠ iStar.val by omega]

private def GPVSimInv1 (st : GPVIBEState n m w ID × Bool) : Prop :=
  (st.1.1.map Prod.fst).Nodup ∧
  ∀ id, (st.1.2.lookup id).isSome = true → (st.1.1.lookup id).isSome = true

private theorem gpvGame4b_inv_preserve_inr (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) {hC kC ab a h' k' ab'}
    (hst : GPVSimInv1 ((hC, kC), ab))
    (hm : (a, ((h', k'), ab')) ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar (.inr id) ((hC, kC), ab)).support) :
    GPVSimInv1 ((h', k'), ab') ∧ h'.length ≤ hC.length + 1 := by
  obtain ⟨hnd, hsub⟩ := hst
  dsimp only [gpvGame4bHandler1] at hm
  cases hlk : hC.lookup id <;> rw [hlk] at hm <;> dsimp only at hm
  · split_ifs at hm
    · supp_cases hm
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
    · supp_cases hm with ⟨u, -, -, ⟨hh, hk⟩, -⟩
      rw [← hh, ← hk]
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
  · supp_cases hm
    exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩

private theorem gpvGame4b_inv_preserve_inl (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) {hC kC ab a h' k' ab'}
    (hst : GPVSimInv1 ((hC, kC), ab))
    (hm : (a, ((h', k'), ab')) ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar (.inl id) ((hC, kC), ab)).support) :
    GPVSimInv1 ((h', k'), ab') ∧ h'.length ≤ hC.length + 1 := by
  obtain ⟨hnd, hsub⟩ := hst
  dsimp only [gpvGame4bHandler1] at hm
  cases hlk : hC.lookup id <;> rw [hlk] at hm <;> dsimp only at hm
  · have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
    split_ifs at hm
    · supp_cases hm
      exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => by rw [List.lookup_cons]; cases (x == id) <;> [exact hsub x hx; rfl]⟩, le_rfl⟩
    · supp_cases hm with ⟨u, -, hk⟩
      rw [hk_none] at hk
      supp_cases hk
      refine ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem id).mp hlk, hnd⟩,
        fun x hx => ?_⟩, le_rfl⟩
      rw [List.lookup_cons] at hx ⊢
      cases hbeq : (x == id) <;> simp only [hbeq] at hx ⊢ <;> [exact hsub x hx; rfl]
  · split_ifs at hm
    · supp_cases hm
      exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩
    · cases hkl : kC.lookup id <;> rw [hkl] at hm <;> dsimp only at hm
      · supp_cases hm
        refine ⟨⟨hnd, fun x hx => ?_⟩, Nat.le_succ _⟩
        by_cases hxeq : x = id
        · subst hxeq; simp [hlk]
        · rw [List.lookup_cons, beq_false_of_ne hxeq] at hx; exact hsub x hx
      · supp_cases hm
        exact ⟨⟨hnd, hsub⟩, Nat.le_succ _⟩

private theorem gpvGame4b_inv_preserve (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hst : GPVSimInv1 st)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈ (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A)
      uSlot iStar q st).support) :
    GPVSimInv1 st' ∧ st'.1.1.length ≤ st.1.1.length + 1 := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  rcases st' with ⟨⟨h', k'⟩, ab'⟩
  cases q with
  | inr id => exact gpvGame4b_inv_preserve_inr D A uSlot iStar id hst hm
  | inl id => exact gpvGame4b_inv_preserve_inl D A uSlot iStar id hst hm

private theorem gpvGame4b_step_sim1_inr (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab)) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inr id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inr id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4bHandler1, hlk, PMF.pure_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc := (gpvExpandSimCache_props D A kC t1 hC hc').2.2 id
    rw [hlk] at hlc
    cases hc_lk : c'.lookup id with
    | none => simp [hc_lk] at hlc
    | some w' =>
      simp only [hc_lk, Option.map_some, Option.some.injEq] at hlc
      simp [gpvIBESimHandler1PMF, hc_lk, hlc]
  | none =>
    have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hst.2 id (by simp [hkl])) (by simp [hlk])
    simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
    by_cases hlen : hC.length = iStar.val
    · simp only [hlen, ↓reduceIte, PMF.pure_bind, gpvExpandSimCache, decide_true,
        PMF.map_comp, Function.comp_def]
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
      have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
      simp [gpvIBESimHandler1PMF, hcn, hlen_c, hlen]
    · rw [ite_eq_right hlen]
      simp only [PMF.bind_map, gpvExpandSimCache, decide_eq_false hlen, Bool.false_eq_true,
        ↓reduceIte, hk_none, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1 (u) : (gpvCondPre D A u).bind (fun e =>
          (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map
            fun c' => (u, ((id, (u, some e)) :: c', ab))) =
          (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).bind fun c' =>
            (gpvCondPre D A u).map fun e => (u, ((id, (u, some e)) :: c', ab)) := by
        simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
      simp_rw [h1]; rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
      have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
      simp only [gpvIBESimHandler1PMF, hcn, hlen_c, hlen, ↓reduceIte]
      have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
        p.map fun pe => (pe.1, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
      simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4b_step_sim1_inl_some (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab)) {u}
    (hlk : hC.lookup id = some u) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inl id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
  by_cases htar : gpvIsTargetKey hC iStar id = true
  · simp only [htar, ↓reduceIte, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨pref, suff, hEq, ht_c, _⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
    simp [gpvIBESimHandler1PMF,
      ht_c (by dsimp only [t1]; rw [← gpvIsTargetKey_eq_suff hst.1 iStar hEq]; exact htar)]
  · have hnotT : ∀ pref suff, hC = pref ++ (id, u) :: suff → t1 id suff.length = false :=
      fun pref suff hEq => by
        dsimp only [t1]
        rw [← gpvIsTargetKey_eq_suff hst.1 iStar hEq]
        exact Bool.eq_false_iff.mpr htar
    cases hkl : kC.lookup id with
    | some e =>
      simp only [htar, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
        PMF.map_comp, Function.comp_def]
      rw [PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨pref, suff, hEq, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
      simp [gpvIBESimHandler1PMF, (hf_c (hnotT pref suff hEq)).1 e hkl]
    | none =>
      simp only [htar, Bool.false_eq_true, ↓reduceIte, PMF.bind_map,
        PMF.map_comp, Function.comp_def]
      have hpull := congrArg (fun p : PMF ((Fin m → ℤ) × GPVIBESimCache n m w ID) =>
        p.map fun (e, c') => (e, (c', ab)))
        (gpvExpandSimCache_extract_pullout D A kC t1 hst.1 hlk hkl hnotT)
      have hL1 : (gpvCondPre D A u).bind (fun e =>
          (gpvExpandSimCache D A ((id, e) :: kC) (fun _ l => decide (l = iStar.val)) hC).map
            fun c' => (e, (c', ab))) =
        (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map fun c' =>
          (match c'.lookup id with | some (_, some e) => e | _ => 0, (c', ab)) := by
        simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hpull
      rw [hL1, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
      obtain ⟨pref, suff, hEq, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t1 hlk hc'
      obtain ⟨e, he_lk⟩ := (hf_c (hnotT pref suff hEq)).2
      simp [gpvIBESimHandler1PMF, he_lk]

private theorem gpvGame4b_step_sim1_inl_none (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (id : ID) (hC : List (ID × (Fin n → ZMod (2 ^ w))))
    (kC : List (ID × (Fin m → ℤ))) (ab : Bool) (hst : GPVSimInv1 ((hC, kC), ab))
    (hlk : hC.lookup id = none) :
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun _ l => decide (l = iStar.val)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).bind
        (gpvIBESimHandler1PMF D A uSlot iStar (.inl id)) := by
  let t1 : ID → ℕ → Bool := fun _ l => decide (l = iStar.val)
  have hnot_h : id ∉ hC.map Prod.fst := (gpvLookup_eq_none_iff_not_mem id).mp hlk
  have hk_none : kC.lookup id = none := by
    cases hkl : kC.lookup id with
    | none => rfl | some e => exact absurd (hst.2 id (by simp [hkl])) (by simp [hlk])
  simp only [gpvGame4bHandler1, hlk, PMF.bind_map, Function.comp_def]
  by_cases hlen : hC.length = iStar.val
  · simp only [hlen, ↓reduceIte, PMF.pure_bind, gpvExpandSimCache, decide_true,
      PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
    have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
    simp [gpvIBESimHandler1PMF, hcn, hlen_c, hlen]
  · rw [ite_eq_right hlen]
    simp only [hk_none, gpvExpandSimCache, decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte,
      List.lookup_cons, beq_self_eq_true, pmf_norm]
    have hstep_u (u) : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kC) (fun _ l => decide (l = iStar.val)) hC).map
          fun c' => (e, ((id, (u, some e)) :: c', ab))) =
        (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).bind fun c' =>
          (gpvCondPre D A u).map fun e => (e, ((id, (u, some e)) :: c', ab)) := by
      simp_rw [gpvExpandSimCache_cons_kCache_not_mem D A kC _ hnot_h]
      simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
    simp_rw [hstep_u]; rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, hlen_c, hlc⟩ := gpvExpandSimCache_props D A kC t1 hC hc'
    have hcn : c'.lookup id = none := Option.map_eq_none_iff.mp (by rw [hlc id, hlk])
    simp only [gpvIBESimHandler1PMF, hcn, hlen_c, hlen, ↓reduceIte]
    have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
      p.map fun pe => (pe.2, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
    simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4b_simulates_sim1 (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) ((ID × Bool × Bool) × List Bool)) :
    (ProbOracleComp.runWith
        (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar) prog
        (([], []), false)).bind
      (fun (a, ((hC, kC), ab)) =>
        ((gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab)).map
          (a, ·)) =
    ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar) prog ([], false) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
    (gpvIBESimHandler1PMF D A uSlot iStar)
    (fun ((hC, kC), ab) =>
      (gpvExpandSimCache D A kC (fun _ l => decide (l = iStar.val)) hC).map (·, ab))
    GPVSimInv1
    (fun q st hst a st' hm => (gpvGame4b_inv_preserve D A uSlot iStar q st hst a st' hm).1)
    (fun q ⟨⟨hC, kC⟩, ab⟩ hst => by
      cases q with
      | inr id => exact gpvGame4b_step_sim1_inr D A uSlot iStar id hC kC ab hst
      | inl id =>
        cases hlk : hC.lookup id with
        | some _ => exact gpvGame4b_step_sim1_inl_some D A uSlot iStar id hC kC ab hst hlk
        | none => exact gpvGame4b_step_sim1_inl_none D A uSlot iStar id hC kC ab hst hlk)
    prog (([], []), false) ⟨List.nodup_nil, fun _ h => by simp at h⟩
  simpa [gpvExpandSimCache] using hsim

private def GPVSimInv2 (idStar : ID) (st : GPVIBEState n m w ID × Bool) : Prop :=
  GPVSimInv1 st ∧ (st.1.1.lookup idStar).isSome = true

private theorem gpvGame4a2_inv_preserve (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (q : ID ⊕ ID) (st : GPVIBEState n m w ID × Bool) (hst : GPVSimInv2 idStar st)
    (a : GPVIBEOracleSpec n m w ID q) (st' : GPVIBEState n m w ID × Bool)
    (hm : (a, st') ∈
      (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar q st).support) :
    GPVSimInv2 idStar st' := by
  rcases st with ⟨⟨hC, kC⟩, ab⟩
  rcases st' with ⟨⟨h', k'⟩, ab'⟩
  obtain ⟨⟨hnd, hsub⟩, hstar⟩ := hst
  cases q with
  | inr id =>
    supp_cases hm [gpvGame4aHandler2] with ⟨⟨u, h0⟩, hms, -, ⟨hh, hk⟩, -⟩
    dsimp only at hh hk
    subst hh
    subst hk
    obtain ⟨hg, hnd', -⟩ := gpvMemoize_step (gpvSyndromeDist D A) id hnd hms
    rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨⟨hnd', hsub⟩, hstar⟩
    · refine ⟨⟨hnd', fun x hx => ?_⟩, ?_⟩
      · rw [List.lookup_cons]
        cases (x == id) <;> [exact hsub x hx; rfl]
      · rw [List.lookup_cons]
        cases (idStar == id) <;> [exact hstar; rfl]
  | inl id =>
    dsimp only [gpvGame4aHandler2] at hm
    split_ifs at hm
    · supp_cases hm
      exact ⟨⟨hnd, hsub⟩, hstar⟩
    · supp_cases hm with ⟨⟨u, h0⟩, hms, hk⟩
      obtain ⟨hg, hnd', -⟩ := gpvMemoize_step (gpvSyndromeDist D A) id hnd hms
      have hsub0 : ∀ x, (kC.lookup x).isSome = true → (h0.lookup x).isSome = true := fun x hx => by
        rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hsub x hx
        · rw [List.lookup_cons]
          cases (x == id) <;> [exact hsub x hx; rfl]
      have hstar0 : (h0.lookup idStar).isSome = true := by
        rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hstar
        · rw [List.lookup_cons]
          cases (idStar == id) <;> [exact hstar; rfl]
      cases hkl : kC.lookup id <;> rw [hkl] at hk
      · supp_cases hk [pmf_norm]
        refine ⟨⟨hnd', fun x hx => ?_⟩, hstar0⟩
        by_cases hxeq : x = id
        · subst hxeq
          rcases hg with ⟨rfl, hlk⟩ | ⟨rfl, _⟩
          · simp [hlk]
          · simp
        · rw [List.lookup_cons, beq_false_of_ne hxeq] at hx
          exact hsub0 x hx
      · supp_cases hk [pmf_norm]
        exact ⟨⟨hnd', hsub0⟩, hstar0⟩

private theorem gpvGame4a2_step_sim2_inr (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hst : GPVSimInv2 idStar ((hC, kC), ab)) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inr id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inr id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  obtain ⟨⟨_, hsub⟩, hstar⟩ := hst
  cases hlk : hC.lookup id with
  | some u =>
    simp only [gpvGame4aHandler2, memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure,
      PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc := (gpvExpandSimCache_props D A kC t2 hC hc').2.2 id
    rw [hlk] at hlc
    cases hc_lk : c'.lookup id with
    | none => simp [hc_lk] at hlc
    | some w' =>
      simp only [hc_lk, Option.map_some, Option.some.injEq] at hlc
      simp [gpvIBESimHandler2PMF, hc_lk, hlc]
  | none =>
    have hne_star : id ≠ idStar := fun heq => by subst heq; simp [hlk] at hstar
    have hk_none : kC.lookup id = none := by
      cases hkl : kC.lookup id with
      | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
    simp only [gpvGame4aHandler2, memoize_of_none _ _ _ hlk, gpvExpandSimCache,
      decide_eq_false hne_star, Bool.false_eq_true, ↓reduceIte, hk_none, pmf_norm]
    have h1 (u) : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map
          fun c' => (u, ((id, (u, some e)) :: c', ab))) =
        (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).bind fun c' =>
          (gpvCondPre D A u).map fun e => (u, ((id, (u, some e)) :: c', ab)) := by
      simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
    simp_rw [h1]; rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hcn : c'.lookup id = none :=
      Option.map_eq_none_iff.mp (by rw [(gpvExpandSimCache_props D A kC t2 hC hc').2.2 id, hlk])
    simp only [gpvIBESimHandler2PMF, hcn]
    have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
      p.map fun pe => (pe.1, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
    simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4a2_step_sim2_inl_some (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hnd : (hC.map Prod.fst).Nodup) (hid : id ≠ idStar) {u} (hlk : hC.lookup id = some u) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inl id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  simp only [gpvGame4aHandler2, gpvIBESimHandler2PMF, hid, ↓reduceIte, PMF.bind_map,
    memoize_of_some _ _ _ _ hlk, PMF.monad_pure_eq_pure, PMF.pure_bind, Function.comp_def]
  cases hkl : kC.lookup id with
  | some e =>
    simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, _, _, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t2 hlk hc'
    simp [(hf_c (decide_eq_false hid)).1 e hkl]
  | none =>
    have hpull := congrArg (fun p : PMF ((Fin m → ℤ) × GPVIBESimCache n m w ID) =>
      p.map fun (e, c') => (e, (c', ab)))
      (gpvExpandSimCache_extract_pullout D A kC t2 hnd hlk hkl (fun _ _ _ => decide_eq_false hid))
    have hL1 : (gpvCondPre D A u).bind (fun e =>
        (gpvExpandSimCache D A ((id, e) :: kC) (fun id _ => decide (id = idStar)) hC).map
          fun c' => (e, (c', ab))) =
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map fun c' =>
        (match c'.lookup id with | some (_, some e) => e | _ => 0, (c', ab)) := by
      simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hpull
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [hL1, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    obtain ⟨_, _, _, _, hf_c⟩ := gpvExpandSimCache_lookup_spec D A kC t2 hlk hc'
    obtain ⟨e, he_lk⟩ := (hf_c (decide_eq_false hid)).2
    simp [he_lk]

private theorem gpvGame4a2_step_sim2_inl_none (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar id : ID)
    (hC : List (ID × (Fin n → ZMod (2 ^ w)))) (kC : List (ID × (Fin m → ℤ))) (ab : Bool)
    (hsub : ∀ x, (kC.lookup x).isSome = true → (hC.lookup x).isSome = true)
    (hid : id ≠ idStar) (hlk : hC.lookup id = none) :
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar (.inl id)
        ((hC, kC), ab)).bind (fun (a, ((h', k'), ab')) =>
        ((gpvExpandSimCache D A k' (fun id _ => decide (id = idStar)) h').map (·, ab')).map
          (a, ·)) =
      ((gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab)).bind
        (gpvIBESimHandler2PMF D A idStar (.inl id)) := by
  let t2 : ID → ℕ → Bool := fun id _ => decide (id = idStar)
  have hnot_h : id ∉ hC.map Prod.fst := (gpvLookup_eq_none_iff_not_mem id).mp hlk
  have hk_none : kC.lookup id = none := by
    cases hkl : kC.lookup id with
    | none => rfl | some e => exact absurd (hsub id (by simp [hkl])) (by simp [hlk])
  simp only [gpvGame4aHandler2, gpvIBESimHandler2PMF, hid, ↓reduceIte,
    memoize_of_none _ _ _ hlk, hk_none, gpvExpandSimCache, decide_false,
    Bool.false_eq_true, List.lookup_cons, beq_self_eq_true, pmf_norm]
  have hstep_u (u) : (gpvCondPre D A u).bind (fun e =>
      (gpvExpandSimCache D A ((id, e) :: kC) (fun id _ => decide (id = idStar)) hC).map
        fun c' => (e, ((id, (u, some e)) :: c', ab))) =
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).bind fun c' =>
        (gpvCondPre D A u).map fun e => (e, ((id, (u, some e)) :: c', ab)) := by
    simp_rw [gpvExpandSimCache_cons_kCache_not_mem D A kC _ hnot_h]
    simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
  simp_rw [hstep_u]; rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
  have hcn : c'.lookup id = none :=
    Option.map_eq_none_iff.mp (by rw [(gpvExpandSimCache_props D A kC t2 hC hc').2.2 id, hlk])
  simp only [hcn]
  have hj := congrArg (fun p : PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) =>
    p.map fun pe => (pe.2, ((id, (pe.1, some pe.2)) :: c', ab))) (gpvBind_condPre_eq_joint D A)
  simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hj

private theorem gpvGame4a2_simulates_sim2 (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (idStar : ID)
    (st₀ : GPVIBEState n m w ID) (hst₀ : GPVSimInv2 idStar (st₀, false))
    (prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) Bool) :
    (ProbOracleComp.runWith (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) prog
        (st₀, false)).map (fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A st₀.2 (fun id _ => decide (id = idStar)) st₀.1).bind fun c₀ =>
        (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar) prog (c₀, false)).map
          fun (b, (_, ab₂)) => if ab₂ then false else b := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
    (gpvIBESimHandler2PMF D A idStar)
    (fun ((hC, kC), ab) =>
      (gpvExpandSimCache D A kC (fun id _ => decide (id = idStar)) hC).map (·, ab))
    (GPVSimInv2 idStar) (gpvGame4a2_inv_preserve D A idStar)
    (fun q ⟨⟨hC, kC⟩, ab⟩ hst => by
      cases q with
      | inr id => exact gpvGame4a2_step_sim2_inr D A idStar id hC kC ab hst
      | inl id =>
        by_cases hid : id = idStar
        · subst hid; simp [gpvGame4aHandler2, gpvIBESimHandler2PMF, Function.comp_def, PMF.map]
        · cases hlk : hC.lookup id with
          | some _ =>
            exact gpvGame4a2_step_sim2_inl_some D A idStar id hC kC ab hst.1.1 hid hlk
          | none =>
            exact gpvGame4a2_step_sim2_inl_none D A idStar id hC kC ab hst.1.2 hid hlk)
    prog (st₀, false) hst₀
  have hmap := congrArg (PMF.map fun (b, (_, ab₂)) => if ab₂ then false else b) hsim
  have hconst (a : Bool × (GPVIBEState n m w ID × Bool)) :
      (gpvExpandSimCache D A a.2.1.2 (fun id _ => decide (id = idStar)) a.2.1.1).map
        (fun _ => if a.2.2 then false else a.1) = PMF.pure (if a.2.2 then false else a.1) :=
    PMF.map_const _ _
  simpa [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, hconst, PMF.map] using hmap

private theorem gpvGame4b_hCache_len_le (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) {α : Type} {prog : ProbOracleComp (GPVIBEOracleSpec n m w ID) α}
    (hq : prog.IsQueryBounded q_1) {a hC₁ kC₁ ab₁}
    (hm : (a, ((hC₁, kC₁), ab₁)) ∈
      (ProbOracleComp.runWith
        (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
        prog (([], []), false)).support) :
    hC₁.length ≤ q_1 := by
  simpa using gpvMeasure_le_of_probQueryBounded
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar)
    (fun s => s.1.1.length) (fun q ⟨⟨hC, kC⟩, ab⟩ a ⟨⟨h', k'⟩, ab'⟩ hs => by
      cases q with
      | inr id =>
        dsimp only [gpvGame4bHandler1] at hs
        cases hlk : hC.lookup id <;> rw [hlk] at hs <;> dsimp only at hs
        · split_ifs at hs <;> [supp_cases hs; supp_cases hs] <;> exact le_rfl
        · supp_cases hs; exact Nat.le_succ _
      | inl id =>
        dsimp only [gpvGame4bHandler1] at hs
        cases hlk : hC.lookup id <;> rw [hlk] at hs <;> dsimp only at hs
        · split_ifs at hs
          · supp_cases hs; exact le_rfl
          · supp_cases hs with ⟨_, -, hk⟩
            cases hkl : kC.lookup id <;> rw [hkl] at hk <;> supp_cases hk <;> exact le_rfl
        · split_ifs at hs
          · supp_cases hs; exact Nat.le_succ _
          · cases hkl : kC.lookup id <;> rw [hkl] at hs <;> supp_cases hs <;>
              exact Nat.le_succ _) hq hm

private theorem gpvExpandSimCache_stage_bridge_lt (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hnd : (hC₁.map Prod.fst).Nodup)
    (hlt : iStar.val < hC₁.length) (htar : gpvIsTargetKey hC₁ iStar idStar = true) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  have hid : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = idStar := by
    unfold gpvIsTargetKey at htar; rw [dite_eq_left hlt] at htar; exact of_decide_eq_true htar
  have hpair : (idStar, (hC₁.reverse[iStar.val]'(by simpa using hlt)).2) ∈ hC₁ := by
    have hm' := List.mem_reverse.mp (List.getElem_mem (by simpa using hlt)); rwa [← hid]
  have hlk := (List.lookup_eq_some_iff_mem hnd).mpr hpair
  rw [hlk]
  have hmap_id : (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
      (fun c₁ => match c₁.lookup idStar with
        | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁ := by
    conv_rhs => rw [← PMF.map_id (gpvExpandSimCache D A kC₁ _ hC₁)]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
    have hlc := (gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).2.2 idStar; rw [hlk] at hlc
    cases hc : c₁.lookup idStar <;> simp [hc] at hlc ⊢
  rw [hmap_id]
  refine gpvExpandSimCache_congr D A kC₁ fun pref id u suff hEq => ?_
  have htarget := gpvIsTargetKey_eq_suff hnd iStar hEq
  by_cases hsf : suff.length = iStar.val
  · have hget : (hC₁.reverse[iStar.val]'(by simpa using hlt)).1 = id := by
      have ht := htarget
      simp only [hsf, decide_true] at ht
      unfold gpvIsTargetKey at ht
      rw [dite_eq_left hlt] at ht
      exact of_decide_eq_true ht
    simp only [decide_eq_true hsf, decide_eq_true (hget.symm.trans hid)]
  · have hne : id ≠ idStar := fun heq => by
      subst heq
      rw [htar] at htarget
      exact hsf (of_decide_eq_true htarget.symm)
    simp only [decide_eq_false hsf, decide_eq_false hne]

private theorem gpvExpandSimCache_stage_bridge_none (D : PMF (Fin m → ℤ))
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) (idStar : ID) {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    (kC₁ : List (ID × (Fin m → ℤ))) (hlen1 : hC₁.length ≤ q_1) (hq1 : iStar.val = q_1)
    (hnone : hC₁.lookup idStar = none) :
    (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
        (fun c₁ => match c₁.lookup idStar with
          | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar))
        (match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁) := by
  rw [hnone]; simp only [gpvExpandSimCache, decide_true, ↓reduceIte]
  have hcongr : gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁ =
      gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar)) hC₁ := by
    refine gpvExpandSimCache_congr D A kC₁ fun pref id u suff hEq => ?_
    have hlt_s : suff.length < hC₁.length := by simp [hEq]; omega
    have hne_s : suff.length ≠ iStar.val := by omega
    have hne_id : id ≠ idStar := fun heq => by
      subst heq
      exact (gpvLookup_eq_none_iff_not_mem id).mp hnone
        (List.mem_map_of_mem (f := Prod.fst) (show (id, u) ∈ hC₁ by rw [hEq]; simp))
    simp only [decide_eq_false hne_s, decide_eq_false hne_id]
  rw [← hcongr]; simp only [PMF.map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
  have hcn : c₁.lookup idStar = none := Option.map_eq_none_iff.mp
    (by rw [(gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).2.2 idStar, hnone])
  simp [hcn]

private theorem gpvSimInv2_insert_idStar {hC₁ : List (ID × (Fin n → ZMod (2 ^ w)))}
    {kC₁ : List (ID × (Fin m → ℤ))} {ab₁ : Bool} (idStar : ID) (uSlot : Fin n → ZMod (2 ^ w))
    (hinv1 : GPVSimInv1 ((hC₁, kC₁), ab₁)) :
    GPVSimInv2 idStar
      ((match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁, kC₁),
        false) := by
  cases hlk : hC₁.lookup idStar with
  | some u => exact ⟨⟨hinv1.1, hinv1.2⟩, by simp [hlk]⟩
  | none =>
    exact ⟨⟨List.nodup_cons.mpr ⟨(gpvLookup_eq_none_iff_not_mem idStar).mp hlk, hinv1.1⟩,
      fun x hx => by
        rw [List.lookup_cons]; cases (x == idStar) <;> [exact hinv1.2 x hx; rfl]⟩, by simp⟩

private theorem gpvIBE_preSlot_unif_step_live
    (D : PMF (Fin m → ℤ)) (adv : GPVIBEAdversary n m w ID) (bit : Bool)
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (uSlot : Fin n → ZMod (2 ^ w))
    (iStar : Fin (q_1 + 1)) {idStar m₀ m₁ st hC₁ kC₁ ab₁}
    (hinv1 : GPVSimInv1 ((hC₁, kC₁), ab₁)) (hlen1 : hC₁.length ≤ q_1)
    (hab : ¬(ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true) :
    let hC₁' := match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁
    (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind (fun ct =>
        (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) (adv.guess st ct)
            ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).bind fun c₁ =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind fun ct =>
          let c₁' := match c₁.lookup idStar with
            | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁
          (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar)
            (adv.guess st ct) (c₁', false)).map fun (b, (_, ab₂)) =>
              if ab₂ then false else b := by
  have hslot : gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar := by
    cases h : decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)
    · simp [h] at hab
    · exact of_decide_eq_true h
  let hC₁' := match hC₁.lookup idStar with | some _ => hC₁ | none => (idStar, uSlot) :: hC₁
  have hst₂ : GPVSimInv2 idStar ((hC₁', kC₁), false) :=
    gpvSimInv2_insert_idStar idStar uSlot hinv1
  have hexpand_eq :
      (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁).map
          (fun c₁ => match c₁.lookup idStar with
            | some _ => c₁ | none => (idStar, (uSlot, none)) :: c₁) =
        gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar)) hC₁' := by
    rcases (gpvTargetSlot_eq_iff_isTargetKey hinv1.1 hlen1 iStar idStar).mp hslot with
      ⟨hlt, htar⟩ | ⟨hq1, hnone⟩
    · exact gpvExpandSimCache_stage_bridge_lt D A uSlot iStar idStar kC₁ hinv1.1 hlt htar
    · exact gpvExpandSimCache_stage_bridge_none D A uSlot iStar idStar kC₁ hlen1 hq1 hnone
  have hL2 :
      (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind (fun ct =>
        (ProbOracleComp.runWith
            (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar) (adv.guess st ct)
            ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) =
      (gpvExpandSimCache D A kC₁ (fun id _ => decide (id = idStar)) hC₁').bind fun c₀ =>
        (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind fun ct =>
          (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar) (adv.guess st ct)
            (c₀, false)).map fun (b, (_, ab₂)) => if ab₂ then false else b := by
    rw [PMF.bind_comm]
    exact PMF.bind_congr_on_support _ _ _ fun ct _ =>
      gpvGame4a2_simulates_sim2 D A idStar (hC₁', kC₁) hst₂ (adv.guess st ct)
  change (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind (fun ct =>
    (ProbOracleComp.runWith (gpvGame4aHandler2 (gpvSyndromeDist D A) (gpvCondPre D A) idStar)
      (adv.guess st ct) ((hC₁', kC₁), false)).map fun (b, (_, ab₂)) => if ab₂ then false else b) = _
  rw [hL2, ← hexpand_eq, PMF.bind_map]
  rfl

private noncomputable def gpvIBESimPreSlotGame (D : PMF (Fin m → ℤ)) (η q_1 : ℕ)
    (adv : GPVIBEAdversary n m w ID) (bit : Bool) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        (ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar)
          (adv.choose A) ([], false)).bind
          fun (((idStar, m₀, m₁), st), (cache₁, ab₁)) =>
            if ab₁ || !decide (gpvTargetSlot q_1 (cache₁.map Prod.fst) idStar = iStar) then
              PMF.pure false
            else
              let cache₁' := match cache₁.lookup idStar with
                | some _ => cache₁
                | none => (idStar, (uSlot, none)) :: cache₁
              (ProbComp.eval (DualRegev.encrypt η ⟨A, uSlot⟩ (if bit then m₁ else m₀))).bind
                fun ct =>
                  (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar)
                    (adv.guess st ct) (cache₁', false)).map fun (b, (_, ab₂)) =>
                      if ab₂ then false else b

private theorem gpvIBE_preSlot_unif_eq_simGame (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) (bit : Bool) :
    gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) adv bit =
      gpvIBESimPreSlotGame D η q_1 adv bit := by
  unfold gpvIBEGamePreSlot gpvIBESimPreSlotGame
  refine PMF.bind_congr_on_support _ _ _ fun A _ =>
    PMF.bind_congr_on_support _ _ _ fun uSlot _ =>
      PMF.bind_congr_on_support _ _ _ fun iStar _ => ?_
  rw [← gpvGame4b_simulates_sim1 D A uSlot iStar (adv.choose A), PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨idStar, m₀, m₁⟩, st⟩, ⟨hC₁, kC₁⟩, ab₁⟩ hm => ?_
  rw [PMF.bind_map, PMF.bind_map]
  have hinv1 := ProbOracleComp.runWith_invariant
    (gpvGame4bHandler1 (gpvSyndromeDist D A) (gpvCondPre D A) uSlot iStar) GPVSimInv1
    (fun q s hs a s' h => (gpvGame4b_inv_preserve D A uSlot iStar q s hs a s' h).1)
    (adv.choose A) (([], []), false) ⟨List.nodup_nil, fun _ h => by simp at h⟩ _ _ hm
  have hlen1 := gpvGame4b_hCache_len_le D A uSlot iStar (hq.1 A) hm
  dsimp only
  by_cases hab : (ab₁ || !decide (gpvTargetSlot q_1 (hC₁.map Prod.fst) idStar = iStar)) = true
  · rw [ite_eq_left hab]
    refine (PMF.bind_const
      (gpvExpandSimCache D A kC₁ (fun _ l => decide (l = iStar.val)) hC₁) _).symm.trans ?_
    refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
    simp only [Function.comp_def]
    rw [(gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).1, ite_eq_left hab]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    refine (gpvIBE_preSlot_unif_step_live D adv bit A uSlot iStar hinv1 hlen1 hab).trans ?_
    refine PMF.bind_congr_on_support _ _ _ fun c₁ hc₁ => ?_
    simp only [Function.comp_def]
    rw [(gpvExpandSimCache_props D A kC₁ _ hC₁ hc₁).1, ite_eq_right hab]

end EagerSim

/-! ### Direct `(m + 1)`-Sample Decision-LWE Reduction -/

section LWEReduction

variable {n m w : ℕ} {ID : Type} [DecidableEq ID]

/-- Direct trapdoor-free `(m + 1)`-sample Decision-LWE distinguisher reducing adaptive ROM
IND-ID-CPA of `gpvIBE` with uniform target digests to `(m + 1)`-sample Decision LWE. Given
challenge matrix `M ∈ ℤ_{2^w}^{(m + 1) × (n + 1)}`, columns `1..n` supply `(uSlot; A)` and
column `0` shifted at entry `0` by `msg * 2 ^ (w - 1)` for a hidden `bit` supplies the Dual-Regev
challenge ciphertext, returning `guess ^^ bit`. -/
@[expose] noncomputable def gpvIBELWEAdv (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID)
    (M : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) : PMF Bool :=
  let A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) := fun i j => M i.succ j.succ
  let uSlot : Fin n → ZMod (2 ^ w) := fun j => M 0 j.succ
  (PMF.uniformOfFintype Bool).bind fun bit =>
    ((PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
      (ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar)
        (adv.choose A) ([], false)).bind
        fun (((idStar, m₀, m₁), st), (cache₁, ab₁)) =>
          if ab₁ || !decide (gpvTargetSlot q_1 (cache₁.map Prod.fst) idStar = iStar) then
            PMF.pure false
          else
            let ct : DualRegev.Ciphertext m w :=
              ⟨fun i => M i.succ 0, M 0 0 + LWE.encodeBit w (if bit then m₁ else m₀)⟩
            let cache₁' := match cache₁.lookup idStar with
              | some _ => cache₁
              | none => (idStar, (uSlot, none)) :: cache₁
            (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar)
              (adv.guess st ct) (cache₁', false)).map fun (b, (_, ab₂)) =>
                if ab₂ then false else b).map (· ^^ bit)

/-- Concrete `(m + 1)`-sample Decision-LWE distinguishing advantage of `gpvIBELWEAdv` for
noise parameter `η` and preimage distribution `D`. -/
@[expose] noncomputable def gpvIBELWEProb (η q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) : ℝ≥0 :=
  Game.advantage
    ((LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv))
    ((PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
      (gpvIBELWEAdv q_1 D adv))

private noncomputable def gpvIBEIdealCipherGame (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) : Game :=
  (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
    (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uSlot =>
      (PMF.uniformOfFintype (Fin (q_1 + 1))).bind fun iStar =>
        (ProbOracleComp.runWith (gpvIBESimHandler1PMF D A uSlot iStar)
          (adv.choose A) ([], false)).bind
          fun (((idStar, _, _), st), (cache₁, ab₁)) =>
            if ab₁ || !decide (gpvTargetSlot q_1 (cache₁.map Prod.fst) idStar = iStar) then
              PMF.pure false
            else
              let cache₁' := match cache₁.lookup idStar with
                | some _ => cache₁
                | none => (idStar, (uSlot, none)) :: cache₁
              (PMF.uniformOfFintype (DualRegev.Ciphertext m w)).bind fun ct =>
                (ProbOracleComp.runWith (gpvIBESimHandler2PMF D A idStar)
                  (adv.guess st ct) (cache₁', false)).map fun (b, (_, ab₂)) =>
                    if ab₂ then false else b

private theorem gpvIBE_uniform_split_publicKey {m n w : ℕ}
    (f : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) → (Fin n → ZMod (2 ^ w)) → PMF Bool) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))).bind
        (fun B => f (fun i j => B i.succ j) (fun j => B 0 j)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun u => f A u := by
  have h :
      (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)))).map
        (fun B => ((fun i j => B i.succ j, fun j => B 0 j) :
          _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w)))) =
        PMF.uniformOfFintype
          (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × (Fin n → ZMod (2 ^ w))) := by
    relabel_uniform (Equiv.mk
      (fun B : _root_.Matrix (Fin (m + 1)) (Fin n) (ZMod (2 ^ w)) =>
        (fun i j => B i.succ j, fun j => B 0 j))
      (fun p => _root_.Matrix.of (Fin.cons p.2 p.1))
      (fun B => by ext i j; refine Fin.cases rfl (fun _ => rfl) i)
      (fun ⟨_, _⟩ => by ext <;> simp))
  have hb := congrArg (PMF.bind · fun p => f p.1 p.2) h
  simpa only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
    Function.comp_def] using hb

private theorem gpvIBE_uniform_split_lweMatrix {m n w : ℕ} :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
      (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun uSlot =>
        (PMF.uniformOfFintype (DualRegev.Ciphertext m w)).map fun c =>
          (_root_.Matrix.of (Fin.cons (Fin.cons c.scalar uSlot)
            (fun i => Fin.cons (c.vector i) (A i))) :
              _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))) =
      PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) := by
  have heq :
      (PMF.uniformOfFintype ((_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) ×
        (Fin n → ZMod (2 ^ w))) × DualRegev.Ciphertext m w)).map
        (fun p => (_root_.Matrix.of (Fin.cons (Fin.cons p.2.scalar p.1.2)
          (fun i => Fin.cons (p.2.vector i) (p.1.1 i))) :
            _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))) =
        PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))) := by
    relabel_uniform (Equiv.mk
      (fun p : (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) ×
          (Fin n → ZMod (2 ^ w))) × DualRegev.Ciphertext m w =>
        (_root_.Matrix.of (Fin.cons (Fin.cons p.2.scalar p.1.2)
          (fun i => Fin.cons (p.2.vector i) (p.1.1 i))) :
            _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w))))
      (fun M => ((fun i j => M i.succ j.succ, fun j => M 0 j.succ),
        ⟨fun i => M i.succ 0, M 0 0⟩))
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext <;> simp)
      (fun M => by
        ext i j
        refine Fin.cases (Fin.cases rfl (fun _ => rfl) j)
          (fun _ => Fin.cases rfl (fun _ => rfl) j) i))
  simpa only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def] using heq

private theorem gpvIBE_realLWE_eq_xor (η q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) :
    (LWE.publicMatrixLaw n (m + 1) (LWE.noiseLaw w η)).bind (gpvIBELWEAdv q_1 D adv) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (gpvIBESimPreSlotGame D η q_1 adv bit).map (· ^^ bit) := by
  simp only [gpvIBELWEAdv, gpvIBESimPreSlotGame, LWE.publicMatrixLaw, DualRegev.encrypt,
    DualRegev.encryptWithCoins, LWE.eval_sampleVector, pmf_norm]
  rw [PMF.pi_fin_succ m (LWE.noiseLaw w η), ← LWE.eval_errorVector_mod m w η]
  simp only [LWE.noiseLaw, LWE.publicMatrix, Fin.cons_zero, Fin.cons_succ, pmf_norm]
  simp_rw [← gpvIBE_uniform_split_publicKey]
  pmf_swap with bit B iStar out
  by_cases hcond :
      (out.2.2 || !decide (gpvTargetSlot q_1 (out.2.1.map Prod.fst) out.1.1.1 = iStar)) = true
  · simp [hcond, PMF.bind_const]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
    pmf_swap with s x x₀
    rfl

private theorem gpvIBE_unifLWE_eq_xor (q_1 : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) :
    (PMF.uniformOfFintype (_root_.Matrix (Fin (m + 1)) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
        (gpvIBELWEAdv q_1 D adv) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (gpvIBEIdealCipherGame q_1 D adv).map (· ^^ bit) := by
  rw [← gpvIBE_uniform_split_lweMatrix]
  simp only [gpvIBELWEAdv, gpvIBEIdealCipherGame, _root_.Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, pmf_norm]
  pmf_swap with bit A uSlot iStar out
  by_cases hcond :
      (out.2.2 || !decide (gpvTargetSlot q_1 (out.2.1.map Prod.fst) out.1.1.1 = iStar)) = true
  · simp [hcond, PMF.bind_const]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    let pad := LWE.encodeBit w (if bit then out.1.1.2.2 else out.1.1.2.1)
    let shiftEquiv : DualRegev.Ciphertext m w ≃ DualRegev.Ciphertext m w :=
      { toFun := fun c => ⟨c.vector, c.scalar + pad⟩
        invFun := fun c => ⟨c.vector, c.scalar - pad⟩
        left_inv := fun _ => by ext <;> simp
        right_inv := fun _ => by ext <;> simp }
    relabel_uniform shiftEquiv

/-- Exact `(m + 1)`-sample Decision-LWE reduction bound for `gpvIBEGamePreSlot` with uniform
target-slot digests (`GamePreSlot Unif`). -/
theorem gpvIBE_preSlot_unif_to_lwe_le {q_1 q_2 : ℕ} (η : ℕ) (D : PMF (Fin m → ℤ))
    (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q_1 q_2) :
    Game.advantage
        (gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          adv false)
        (gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
          adv true) ≤
      2 * gpvIBELWEProb η q_1 D adv := by
  have hsim : ∀ bit : Bool,
      gpvIBEGamePreSlot D η q_1 (fun _ => PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) adv bit =
        gpvIBESimPreSlotGame D η q_1 adv bit :=
    fun bit => gpvIBE_preSlot_unif_eq_simGame D adv hq bit
  simp only [hsim, gpvIBELWEProb]
  simpa [gpvIBE_realLWE_eq_xor, gpvIBE_unifLWE_eq_xor, Game.advantage_self, add_zero] using
    Game.advantage_le_two_mul_uniform_bool_xor
      (gpvIBESimPreSlotGame D η q_1 adv)
      (fun _ => gpvIBEIdealCipherGame q_1 D adv)

end LWEReduction

end Cslib.Crypto.GPVIBE
