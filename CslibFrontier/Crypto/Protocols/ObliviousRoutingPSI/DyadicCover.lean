/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Canonical Dyadic Interval Cover

Canonical dyadic interval decomposition used by the oblivious-protocol-routing fuzzy PSI scheme of
[RichardsonRosulekXu2024] (ePrint 2024/1642; cf. Garimella–Rosulek–Singh, CRYPTO 2022): maximal
aligned dyadic blocks `(step, idx) ↦ [idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]` contained in
`[lo, hi]` partition `[lo, hi]` with at most two blocks per scale.

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.InBlock`: membership `x / 2 ^ I.1 = I.2` of `x` in
  dyadic block `I = (step, idx)`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.BlockSub`: inclusion of `(s, idx)` in `[lo, hi]`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.IsCanonicalBlock`: maximal dyadic blocks of
  `[lo, hi]`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.dyadicCover`: computable finset of canonical dyadic
  blocks covering `[lo, hi]`.

## Main results

* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.dyadicCover_partition`: `lo ≤ x ∧ x ≤ hi` holds iff
  `x` lies in a unique block of `dyadicCover lo hi`.
* `Cslib.Crypto.Protocols.ObliviousRoutingPSI.card_dyadicCover_le_log`: `(dyadicCover lo hi).card`
  is at most `2 * (Nat.log 2 (hi - lo + 1) + 1)`.
-/

public section

namespace Cslib.Crypto.Protocols.ObliviousRoutingPSI

/-- `x` lies in the aligned dyadic block `I = (step, idx)`, i.e. in
`[idx * 2 ^ step, (idx + 1) * 2 ^ step - 1]`. -/
@[expose] def InBlock (x : ℕ) (I : ℕ × ℕ) : Prop := x / 2 ^ I.1 = I.2

instance (x : ℕ) (I : ℕ × ℕ) : Decidable (InBlock x I) :=
  inferInstanceAs (Decidable (x / 2 ^ I.1 = I.2))

/-- The aligned dyadic block `(s, idx)` is contained in the integer interval `[lo, hi]`. -/
@[expose] def BlockSub (lo hi s idx : ℕ) : Prop :=
  lo ≤ idx * 2 ^ s ∧ (idx + 1) * 2 ^ s ≤ hi + 1

instance (lo hi s idx : ℕ) : Decidable (BlockSub lo hi s idx) :=
  inferInstanceAs (Decidable (lo ≤ idx * 2 ^ s ∧ (idx + 1) * 2 ^ s ≤ hi + 1))

/-- A canonical block of `[lo, hi]`: contained in `[lo, hi]`, while its parent is not. -/
@[expose] def IsCanonicalBlock (lo hi : ℕ) (I : ℕ × ℕ) : Prop :=
  BlockSub lo hi I.1 I.2 ∧ ¬ BlockSub lo hi (I.1 + 1) (I.2 / 2)

instance (lo hi : ℕ) (I : ℕ × ℕ) : Decidable (IsCanonicalBlock lo hi I) :=
  inferInstanceAs (Decidable (BlockSub lo hi I.1 I.2 ∧ ¬ BlockSub lo hi (I.1 + 1) (I.2 / 2)))

/-- Canonical dyadic decomposition of `[lo, hi]`: all maximal aligned dyadic blocks `(step, idx)`
contained in `[lo, hi]`. -/
@[expose] def dyadicCover (lo hi : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.log 2 (hi - lo + 1) + 1)) ×ˢ (Finset.range (hi + 1))).filter
    (IsCanonicalBlock lo hi)

/-- Semantic form of `BlockSub`: every point of the block lies in `[lo, hi]`. -/
theorem blockSub_iff {lo hi s idx : ℕ} :
    BlockSub lo hi s idx ↔ ∀ y, y / 2 ^ s = idx → lo ≤ y ∧ y ≤ hi := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  constructor
  · rintro ⟨h1, h2⟩ y rfl
    have a := Nat.div_mul_le_self y (2 ^ s)
    have b := Nat.lt_div_mul_add (a := y) hp
    have c := add_one_mul (y / 2 ^ s) (2 ^ s)
    constructor <;> omega
  · intro h
    have h1 := (h (idx * 2 ^ s) (Nat.mul_div_cancel idx hp)).1
    have c := add_one_mul idx (2 ^ s)
    have hd : ((idx + 1) * 2 ^ s - 1) / 2 ^ s = idx :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 := (h _ hd).2
    exact ⟨h1, by omega⟩

/-- Membership in `dyadicCover` is exactly canonicity. -/
theorem mem_dyadicCover {lo hi : ℕ} {I : ℕ × ℕ} :
    I ∈ dyadicCover lo hi ↔ IsCanonicalBlock lo hi I := by
  unfold dyadicCover
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := h
    have c := add_one_mul I.2 (2 ^ I.1)
    have hp : 2 ^ I.1 ≤ hi - lo + 1 := by omega
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hp)
  · obtain ⟨⟨h1, h2⟩, -⟩ := h
    have : I.2 + 1 ≤ (I.2 + 1) * 2 ^ I.1 :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos I.1)
    omega

/-- Every block of `dyadicCover lo hi` has size at most `hi + 1 - lo`. -/
theorem pow_le_of_mem_dyadicCover {lo hi : ℕ} {I : ℕ × ℕ} (h : I ∈ dyadicCover lo hi) :
    2 ^ I.1 ≤ hi + 1 - lo := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_dyadicCover.1 h
  have c := add_one_mul I.2 (2 ^ I.1)
  omega

/-- Every point of a block of `dyadicCover lo hi` lies in `[lo, hi]`. -/
theorem mem_Icc_of_mem_dyadicCover {lo hi x : ℕ} {I : ℕ × ℕ} (h : I ∈ dyadicCover lo hi)
    (hx : InBlock x I) : lo ≤ x ∧ x ≤ hi :=
  blockSub_iff.1 (mem_dyadicCover.1 h).1 x hx

private theorem blockSub_mono {lo hi x s t : ℕ} (hst : s ≤ t)
    (h : BlockSub lo hi t (x / 2 ^ t)) : BlockSub lo hi s (x / 2 ^ s) := by
  rw [blockSub_iff] at h ⊢
  intro y hy
  apply h y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hy]

private theorem div_two_pow_div_two (x s : ℕ) : x / 2 ^ s / 2 = x / 2 ^ (s + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem exists_not_blockSub (lo hi x : ℕ) :
    ∃ s, ¬ BlockSub lo hi (s + 1) (x / 2 ^ (s + 1)) := by
  refine ⟨hi, fun ⟨_, h⟩ => ?_⟩
  have h1 : hi + 1 < 2 ^ (hi + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (hi + 1) ≤ (x / 2 ^ (hi + 1) + 1) * 2 ^ (hi + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  generalize 2 ^ (hi + 1) = P at h h1 h2
  omega

private theorem blockSub_of_lt_find {lo hi x : ℕ} (hx : lo ≤ x ∧ x ≤ hi) :
    ∀ s, (∀ t < s, BlockSub lo hi (t + 1) (x / 2 ^ (t + 1))) → BlockSub lo hi s (x / 2 ^ s)
  | 0, _ => by
    simp only [BlockSub, pow_zero, Nat.div_one, mul_one]
    omega
  | t + 1, h => h t (Nat.lt_succ_self t)

/-- **Exact disjoint partition**: a point lies in `[lo, hi]` iff it lies in exactly one block of
`dyadicCover lo hi` (its unique canonical ancestor). -/
theorem dyadicCover_partition (lo hi x : ℕ) :
    (lo ≤ x ∧ x ≤ hi) ↔ ∃! I, I ∈ dyadicCover lo hi ∧ InBlock x I := by
  classical
  constructor
  · intro hx
    have hex := exists_not_blockSub lo hi x
    refine ⟨(Nat.find hex, x / 2 ^ Nat.find hex), ⟨mem_dyadicCover.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact blockSub_of_lt_find hx _ fun t ht => not_not.1 (Nat.find_min hex ht)
    · change ¬ BlockSub lo hi (Nat.find hex + 1) (x / 2 ^ Nat.find hex / 2)
      rw [div_two_pow_div_two]
      exact Nat.find_spec hex
    · rintro ⟨s, idx⟩ ⟨hmem, hin⟩
      obtain ⟨h1, h2⟩ := mem_dyadicCover.1 hmem
      change x / 2 ^ s = idx at hin
      subst hin
      change ¬ BlockSub lo hi (s + 1) (x / 2 ^ s / 2) at h2
      rw [div_two_pow_div_two] at h2
      have hle : Nat.find hex ≤ s := Nat.find_min' hex h2
      have hge : s ≤ Nat.find hex := by
        by_contra hlt
        exact Nat.find_spec hex (blockSub_mono (by omega) h1)
      obtain rfl : s = Nat.find hex := le_antisymm hge hle
      rfl
  · rintro ⟨I, ⟨hmem, hin⟩, -⟩
    exact mem_Icc_of_mem_dyadicCover hmem hin

private theorem canonical_idx_cases {lo hi s a : ℕ} (h : IsCanonicalBlock lo hi (s, a)) :
    a = (lo + 2 ^ s - 1) / 2 ^ s ∨ a = (hi + 1) / 2 ^ s - 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [BlockSub] at h1 h2 h3
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  rw [pow_succ] at h3
  generalize 2 ^ s = p at hp h1 h2 h3 ⊢
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' a
  · right
    have e0 : 2 * q / 2 = q := by omega
    have e1 : q * (p * 2) = 2 * (q * p) := by ring
    have e2 : (q + 1) * (p * 2) = 2 * (q * p) + 2 * p := by ring
    have e3 : 2 * q * p = 2 * (q * p) := by ring
    have e4 : (2 * q + 1) * p = 2 * (q * p) + p := by ring
    have e5 : (2 * q + 1 + 1) * p = 2 * (q * p) + 2 * p := by ring
    rw [e0, e1, e2] at h3
    rw [e3] at h1
    have h2' := h2
    rw [e4] at h2
    have hd : (hi + 1) / p = 2 * q + 1 :=
      Nat.div_eq_of_lt_le h2' (by rw [e5]; omega)
    omega
  · left
    have e0 : (2 * q + 1) / 2 = q := by omega
    have e1 : q * (p * 2) = 2 * (q * p) := by ring
    have e2 : (q + 1) * (p * 2) = 2 * (q * p) + 2 * p := by ring
    have e4 : (2 * q + 1) * p = 2 * (q * p) + p := by ring
    have e5 : (2 * q + 1 + 1) * p = 2 * (q * p) + 2 * p := by ring
    rw [e0, e1, e2] at h3
    rw [e4] at h1
    rw [e5] at h2
    have hd : (lo + p - 1) / p = 2 * q + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

/-- **Logarithmic cover size**: `dyadicCover lo hi` has at most two blocks per level, hence at
most `2 * (Nat.log 2 (hi - lo + 1) + 1)` blocks. -/
theorem card_dyadicCover_le_log (lo hi : ℕ) :
    (dyadicCover lo hi).card ≤ 2 * (Nat.log 2 (hi - lo + 1) + 1) := by
  set L := Nat.log 2 (hi - lo + 1) + 1
  have hsub : dyadicCover lo hi ⊆ (Finset.range L).biUnion
      (fun s => {(s, (lo + 2 ^ s - 1) / 2 ^ s), (s, (hi + 1) / 2 ^ s - 1)}) := by
    rintro ⟨s, a⟩ hI
    have hr : s < L :=
      Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hI).1).1
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.2 hr, ?_⟩
    rcases canonical_idx_cases (mem_dyadicCover.1 hI) with h | h <;> simp [h]
  calc
    (dyadicCover lo hi).card ≤
        ((Finset.range L).biUnion
          (fun s => {(s, (lo + 2 ^ s - 1) / 2 ^ s), (s, (hi + 1) / 2 ^ s - 1)})).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.range L,
          ({(s, (lo + 2 ^ s - 1) / 2 ^ s), (s, (hi + 1) / 2 ^ s - 1)} :
            Finset (ℕ × ℕ)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.range L, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * L := by simp [mul_comm]

/-- Straddling boundary check: `[7, 8]` decomposes into `{(0, 7), (0, 8)}`. -/
private example : dyadicCover 7 8 = {(0, 7), (0, 8)} := by
  decide

end Cslib.Crypto.Protocols.ObliviousRoutingPSI
