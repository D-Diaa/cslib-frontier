/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PFMDBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Prefix-Free Merkle–Damgård Indifferentiability

This module completes the indifferentiability upper bound for prefix-free Merkle–Damgård iteration
(`prefixFreeMDConstruction`) over any decodable prefix-free encoding
(`Cslib.Crypto.PRF.IsPrefixFreeEncoding`) via `simPrefixFreeMD`, proving distinguishing advantage
at most `Q² / |H|` for compression-call budget `Q` (after [CoronDodisMalinaudPuniya2005]), and
instantiates the bound concretely with `Cslib.Crypto.PRF.stopBitEncode`.

## Scope

* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted.

## Main definitions

* `Cslib.Crypto.stopBitDecode`: exact partial inverse to `Cslib.Crypto.PRF.stopBitEncode`.
* `Cslib.Crypto.mdIndiffCountH`, `Cslib.Crypto.mdIndiffCountP`,
  `Cslib.Crypto.mdIndiffPayloadLenLe`: hash/primitive query counters and block-length predicate.

## Main results

* `Cslib.Crypto.prefixFreeMD_indifferentiable`: prefix-free Merkle–Damgård indifferentiability
  upper bound `Q² / |H|`.
* `Cslib.Crypto.stopBitDecode_eq_some_iff`: exact decoder correctness for `stopBitEncode`.
* `Cslib.Crypto.prefixFreeMD_stopBitEncode_indifferentiable`: instantiation for `stopBitEncode`
  with `Q = qH * L + qF`.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF
open scoped ENNReal

section PrefixFreeMDWeighted

open Classical in
private theorem mdWeighted_uniform_single {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (f : H × B → H) (p : H × B)
    (st : MDIndiffCoupledState M H B) (F : H → MDIndiffCoupledState M H B)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : (f p, F (f p)) ∈ ((PMF.uniformOfFintype H).map fun y => (y, F y)).support →
      mdIndiffConsistent iv pf f (F (f p)) →
      g (f p, F (f p)) ≤
        (Fintype.card H : ℝ≥0∞) ^ ((F (f p)).table.length + mdIndiffPending iv pf (F (f p))))
    (hcons : mdIndiffConsistent iv pf f (F (f p)) →
      (F (f p)).table.length + mdIndiffPending iv pf (F (f p)) =
        st.table.length + mdIndiffPending iv pf st + 1) :
    (∑' y : H × MDIndiffCoupledState M H B,
        if y ∈ ((PMF.uniformOfFintype H).map fun y => (y, F y)).support ∧
            mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p then
          ((PMF.uniformOfFintype H).map fun y => (y, F y)) y * g y
        else 0) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hcard_inv : (Fintype.card H : ℝ≥0∞)⁻¹ * (Fintype.card H : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rw [tsum_eq_single (f p, F (f p))]
  · split_ifs with h
    · have hmass : ((PMF.uniformOfFintype H).map fun y => (y, F y)) (f p, F (f p)) =
          (Fintype.card H : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single (f p)]
        · simp
        · intro y hy; simp [Ne.symm hy]
      rw [hmass]
      calc _ ≤ (Fintype.card H : ℝ≥0∞)⁻¹ *
                (Fintype.card H : ℝ≥0∞) ^
                  ((F (f p)).table.length + mdIndiffPending iv pf (F (f p))) :=
            mul_le_mul_of_nonneg_left (hg h.1 h.2.1) zero_le
        _ = (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
            rw [hcons h.2.1, pow_succ', ← mul_assoc, hcard_inv, one_mul]
    · exact zero_le
  · intro x hx
    split_ifs with h
    · exfalso
      have hmem := h.1; rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨y, _, rfl⟩ := hmem
      exact hx (Prod.ext h.2.2 (congrArg F h.2.2))
    · rfl

private theorem mdPending_nonleaf_eq {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B] {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hlu : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hfr : ¬mdIndiffTouched iv st.table y) (tr' : H → Option (List B)) (b' : Bool) :
    mdIndiffPending iv pf { st with table := (p, y) :: st.table, tree := tr', bad := b' } =
      mdIndiffPending iv pf st := by
  have hwalk := mdIndiffWalk_cons_nonleaf_eq hpf hpfInv hinv hlu hnonleaf hfr
  unfold mdIndiffPending; congr 1
  exact List.filter_congr fun q _ => by rw [hwalk q.1]

open Classical in
private theorem mdPhase2Step_weighted_leaf {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (pref : List B) (m : M)
    (hlu : st.table.lookup p = none) (htr : st.tree p.1 = some pref)
    (hi : pfInv (pref ++ [p.2]) = some m)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (mdIndiffPhase2Step iv pfInv p st).support, mdIndiffConsistent iv pf f y.2 →
      y.1 = f p → g y ≤ (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) :
    (∑' y : H × MDIndiffCoupledState M H B,
        if y ∈ (mdIndiffPhase2Step iv pfInv p st).support ∧
            mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p then
          mdIndiffPhase2Step iv pfInv p st y * g y
        else 0) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  obtain ⟨_, hinv, _, _⟩ := hc
  have hpfm : pf m = pref ++ [p.2] := (hpfInv _ _).mp hi
  cases hcm : st.cacheF.lookup m with
  | some y =>
    have hstep : mdIndiffPhase2Step iv pfInv p st =
        PMF.pure (y, { st with table := (p, y) :: st.table }) := by
      simp [mdIndiffPhase2Step, hlu, htr, hi, hcm]
    rw [hstep, tsum_eq_single (y, { st with table := (p, y) :: st.table })]
    · split_ifs with h
      · have hleaf := mdIndiffGoodInv_cons_leaf hpf hinv hlu htr hpfm hinv.cacheF_nodup
          hcm (fun _ _ => rfl)
        have hpend := mdIndiffPending_leaf_hit (st := st)
          (st' := { st with table := (p, y) :: st.table })
          rfl hinv.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
        have hlen : ({ st with table := (p, y) :: st.table }).table.length +
            mdIndiffPending iv pf { st with table := (p, y) :: st.table } =
            st.table.length + mdIndiffPending iv pf st := by simp; omega
        rw [PMF.pure_apply_self, one_mul, ← hlen]; exact hg _ (hstep ▸ h.1) h.2.1 h.2.2
      · exact zero_le
    · intro x hx; split_ifs <;> simp [PMF.pure_apply_of_ne _ _ hx]
  | none =>
    have hstep : mdIndiffPhase2Step iv pfInv p st =
        (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepOffTree iv st p y) := by
      simp [mdIndiffPhase2Step, hlu, htr, hi, hcm]
    rw [hstep]
    refine mdWeighted_uniform_single f p st _ g (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) ?_
    intro hcons; exfalso
    have hwalkm : mdIndiffWalk ((p, f p) :: st.table) iv (pf m) = some (f p) := by
      rw [hpfm, mdIndiffWalk_concat, mdIndiffWalk_cons_preserve hlu (hinv.tree_walk p.1 pref htr)]
      simp
    have := hcons.2.1.completed_eq_cache m (f p) hwalkm
    simp [mdIndiffStepOffTree, hcm] at this

open Classical in
private theorem mdPhase2Step_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (mdIndiffPhase2Step iv pfInv p st).support, mdIndiffConsistent iv pf f y.2 →
      y.1 = f p → g y ≤ (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) :
    (∑' y : H × MDIndiffCoupledState M H B,
        if y ∈ (mdIndiffPhase2Step iv pfInv p st).support ∧
            mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p then
          mdIndiffPhase2Step iv pfInv p st y * g y
        else 0) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hbad := hc.1
  have hinv := hc.2.1
  cases hlu : st.table.lookup p with
  | some y =>
    have hstep : mdIndiffPhase2Step iv pfInv p st = PMF.pure (y, st) := by
      simp [mdIndiffPhase2Step, hlu]
    rw [hstep, tsum_eq_single (y, st)]
    · split_ifs with h
      · rw [PMF.pure_apply_self, one_mul]; exact hg _ (hstep ▸ h.1) h.2.1 h.2.2
      · exact zero_le
    · intro x hx; split_ifs <;> simp [PMF.pure_apply_of_ne _ _ hx]
  | none =>
    cases htr : st.tree p.1 with
    | none =>
      have hstep : mdIndiffPhase2Step iv pfInv p st =
          (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepOffTree iv st p y) := by
        simp [mdIndiffPhase2Step, hlu, htr]
      rw [hstep]
      refine mdWeighted_uniform_single f p st _ g (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) ?_
      intro hcons
      have hfr : ¬mdIndiffTouched iv st.table (f p) := by
        rw [← mdIndiffTouchedBool_eq_true_iff]
        have := hcons.1; simp [mdIndiffStepOffTree, hbad] at this; simp [this]
      have hp := mdPending_nonleaf_eq hpf hpfInv hinv hlu
        (fun _ h => by rw [htr] at h; simp at h) hfr st.tree
        (st.bad || mdIndiffTouchedBool iv st.table (f p))
      simp [mdIndiffStepOffTree, hp]; omega
    | some pref =>
      cases hi : pfInv (pref ++ [p.2]) with
      | none =>
        have hstep : mdIndiffPhase2Step iv pfInv p st =
            (PMF.uniformOfFintype H).map fun y => (y, mdIndiffStepOnTree iv st p y) := by
          simp [mdIndiffPhase2Step, hlu, htr, hi]
        rw [hstep]
        refine mdWeighted_uniform_single f p st _ g (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) ?_
        intro hcons
        have hfr : ¬mdIndiffTouched iv st.table (f p) := by
          rw [← mdIndiffTouchedBool_eq_true_iff]
          have := hcons.1; simp [mdIndiffStepOnTree, hbad] at this; simp [this]
        have hp := mdPending_nonleaf_eq hpf hpfInv hinv hlu
          (fun _ h => by rw [htr] at h; cases h; exact hi) hfr (mdIndiffUpdateTree st.tree p (f p))
          (st.bad || mdIndiffTouchedBool iv st.table (f p))
        simp [mdIndiffStepOnTree, hp]; omega
      | some m => exact mdPhase2Step_weighted_leaf hpf hpfInv f p st hc pref m hlu htr hi g hg

open Classical in
private theorem mdBind_tsum_le {α β : Type} (p : PMF α) (k : α → PMF β)
    (P : α → Prop) (Q : β → Prop) (w : β → ℝ≥0∞)
    (hback : ∀ a b, a ∈ p.support → b ∈ (k a).support → Q b → P a) :
    (∑' b : β, if b ∈ (p.bind k).support ∧ Q b then (p.bind k) b * w b else 0) ≤
      ∑' a : α, if a ∈ p.support ∧ P a then
        p a * (∑' b : β, if b ∈ (k a).support ∧ Q b then k a b * w b else 0) else 0 := by
  calc _ ≤ ∑' b, ∑' a, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
            p a * (k a b * w b) else 0 := by
          refine tsum_le_tsum fun b => ?_
          split_ifs with hb
          · rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            refine tsum_le_tsum fun a => ?_
            by_cases h1 : a ∈ p.support
            · by_cases h2 : b ∈ (k a).support
              · rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2, hb.2⟩ h, mul_assoc]
              · rw [(PMF.apply_eq_zero_iff _ _).mpr h2, mul_zero, zero_mul]; exact zero_le
            · rw [(PMF.apply_eq_zero_iff _ _).mpr h1, zero_mul, zero_mul]; exact zero_le
          · exact zero_le
    _ = ∑' a, ∑' b, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
          p a * (k a b * w b) else 0 := tsum_comm
    _ ≤ _ := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ p.support ∧ P a
          · rw [ite_eq_left_iff.mpr fun h => absurd ha h, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun b => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
            · exact zero_le
            · rw [mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
            exact le_of_eq (tsum_eq_zero_iff.mpr fun b => by
              split_ifs with hab
              · exact absurd ⟨hab.1, hback a b hab.1 hab.2.1 hab.2.2⟩ ha
              · rfl)

open Classical in
private theorem mdPhase2Blocks_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) {m : M} {pref suf : List B} (hcat : pf m = pref ++ suf)
    (h : H) (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (hmc : (st.cacheF.lookup m).isSome) (hpref : mdIndiffWalk st.table iv pref = some h)
    (g : MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ x ∈ ((mdIndiffPhase2Blocks iv pfInv h suf).run st).support,
      mdIndiffConsistent iv pf f x.2 →
      g x.2 ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + mdIndiffPending iv pf x.2)) :
    (∑' x : H × MDIndiffCoupledState M H B,
        if x ∈ ((mdIndiffPhase2Blocks iv pfInv h suf).run st).support ∧
            mdIndiffConsistent iv pf f x.2 then
          ((mdIndiffPhase2Blocks iv pfInv h suf).run st) x * g x.2
        else 0) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction suf generalizing pref h st with
  | nil =>
    rw [tsum_eq_single (h, st)]
    · split_ifs with h1
      · simp only [mdIndiffPhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.pure_apply_self, one_mul]
        exact hg _ h1.1 h1.2
      · exact zero_le
    · intro x hx; split_ifs <;> simp [mdIndiffPhase2Blocks, PMF.pure_apply_of_ne _ _ hx]
  | cons b bs ih =>
    simp only [mdIndiffPhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (mdBind_tsum_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f (h, b))
      (fun x : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x : H × MDIndiffCoupledState M H B => g x.2) ?_).trans ?_
    · intro y x hy1 hx2 hxcons
      have hgrow1 := mdIndiffPhase2Step_grow iv pfInv (h, b) st y hy1
      have hgrow2 := mdIndiffPhase2Blocks_grow iv pfInv y.1 bs y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1; rw [hgrow2.2.1 hb] at hxb; exact Bool.noConfusion hxb
      have hyeq : y.1 = f (h, b) := (hxcons.2.2.1 _ (hgrow2.2.2.1 _ hgrow1.2.2.2.1)).symm
      have hyinv := (mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.1 hc.2.1
        hmc hpref hy1 hybad).1
      exact ⟨⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hgrow2.2.2.1 e he),
        hgrow1.2.2.2.2.1 ▸ hc.2.2.2⟩, hyeq⟩
    · refine (tsum_le_tsum fun y => ?_).trans (mdPhase2Step_weighted hpf hpfInv f (h, b) st hc
        (fun y => ∑' x : H × MDIndiffCoupledState M H B,
          if x ∈ ((mdIndiffPhase2Blocks iv pfInv y.1 bs).run y.2).support ∧
              mdIndiffConsistent iv pf f x.2 then
            ((mdIndiffPhase2Blocks iv pfInv y.1 bs).run y.2) x * g x.2 else 0)
        fun y hy1 hycons _ => ?_)
      · split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1 h2
        · exact bot_le
        · exact le_rfl
      · have hycf := (mdIndiffPhase2Step_grow iv pfInv (h, b) st y hy1).2.2.2.2.1
        have hywalk := (mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.1 hc.2.1
          hmc hpref hy1 hycons.1).2
        exact ih (by simpa [List.append_assoc] using hcat) y.1 y.2 hycons (hycf ▸ hmc) hywalk
          fun x hx2 hxcons => hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons

private theorem mdPhase2All_cons_step {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {m : M} {ms : List M} {st : MDIndiffCoupledState M H B}
    (hs : st.bad = false) (hinv : MDIndiffGoodInv iv pf st)
    (hmc : ∀ m' ∈ m :: ms, (st.cacheF.lookup m').isSome)
    (hpend : ∀ m', (st.cacheF.lookup m').isSome →
      (mdIndiffWalk st.table iv (pf m')).isNone → m' ∈ m :: ms)
    {y : H × MDIndiffCoupledState M H B}
    (hy1 : y ∈ ((mdIndiffPhase2Blocks iv pfInv iv (pf m)).run st).support)
    (hybad : y.2.bad = false) (hyinv : MDIndiffGoodInv iv pf y.2) :
    (∀ m' ∈ ms, (y.2.cacheF.lookup m').isSome) ∧
      ∀ m', (y.2.cacheF.lookup m').isSome →
        (mdIndiffWalk y.2.table iv (pf m')).isNone → m' ∈ ms := by
  have hgrow := mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) st y hy1
  have hym := (mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := []) (suf := pf m)
    rfl hs hinv (hmc m List.mem_cons_self) rfl hy1 hybad).2
  refine ⟨fun m' hm' => hgrow.2.2.2.1 ▸ hmc m' (List.mem_cons_of_mem _ hm'), fun m' hm' hnone => ?_⟩
  have hne : m' ≠ m := fun heq => by
    subst heq; cases hw : mdIndiffWalk y.2.table iv (pf m') <;> simp [hw] at hym hnone
  have hold : (mdIndiffWalk st.table iv (pf m')).isNone := by
    cases hw : mdIndiffWalk st.table iv (pf m') with
    | none => rfl
    | some v => simp [mdIndiffWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup hw] at hnone
  rcases List.mem_cons.mp (hpend m' (hgrow.2.2.2.1 ▸ hm') hold) with rfl | hrest
  · exact absurd rfl hne
  · exact hrest

open Classical in
private theorem mdPhase2All_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (ms : List M) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    (hpend : ∀ m, (st.cacheF.lookup m).isSome →
      (mdIndiffWalk st.table iv (pf m)).isNone → m ∈ ms) :
    (∑' x : Unit × MDIndiffCoupledState M H B,
        if x ∈ ((mdIndiffPhase2All iv pf pfInv ms).run st).support ∧
            mdIndiffConsistent iv pf f x.2 then
          ((mdIndiffPhase2All iv pf pfInv ms).run st) x * (Fintype.card H : ℝ≥0∞) ^ x.2.table.length
        else 0) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction ms generalizing st with
  | nil =>
    have hp0 : mdIndiffPending iv pf st = 0 := by
      unfold mdIndiffPending; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hnone
      exact List.not_mem_nil (hpend p.1
        (by simp [mdIndiffLookup_of_mem_pairwise hc.2.1.cacheF_nodup hp]) hnone)
    rw [tsum_eq_single ((), st)]
    · split_ifs <;> simp [mdIndiffPhase2All, hp0]
    · intro x hx; split_ifs <;> simp [mdIndiffPhase2All, PMF.pure_apply_of_ne _ _ hx]
  | cons m ms ih =>
    simp only [mdIndiffPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (mdBind_tsum_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2)
      (fun x : Unit × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ?_).trans ?_
    · intro y x hy1 hx2 hxcons
      have hmon2 := mdIndiffPhase2All_mono iv pf pfInv ms y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1; rw [hmon2.1 hb] at hxb; exact Bool.noConfusion hxb
      have hyinv := (mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := []) (suf := pf m)
        rfl hc.1 hc.2.1 (hmc m List.mem_cons_self) rfl hy1 hybad).1
      have hycf := (mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) st y hy1).2.2.2.1
      exact ⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hmon2.2.1 e he), hycf ▸ hc.2.2.2⟩
    · refine (tsum_le_tsum fun y => by split_ifs <;> exact le_rfl).trans
        (mdPhase2Blocks_weighted hpf hpfInv f (pref := []) (suf := pf m) rfl iv st hc
          (hmc m List.mem_cons_self) rfl
          (fun s => ∑' x : Unit × MDIndiffCoupledState M H B,
            if x ∈ ((mdIndiffPhase2All iv pf pfInv ms).run s).support ∧
                mdIndiffConsistent iv pf f x.2 then
              ((mdIndiffPhase2All iv pf pfInv ms).run s) x *
                (Fintype.card H : ℝ≥0∞) ^ x.2.table.length else 0)
          fun y hy1 hycons => ?_)
      obtain ⟨h1, h2⟩ := mdPhase2All_cons_step hpf hpfInv hc.1 hc.2.1 hmc hpend hy1 hycons.1
        hycons.2.1
      exact ih y.2 hycons h1 h2

open Classical in
private theorem mdCoupled_weighted_pure {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (a b : Bool) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) :
    let D : ProbOracleComp (IndiffSpec M H (H × B) H) Bool := pure a
    (∑' st' : MDIndiffCoupledState M H B,
        if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv D st).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv D st (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f D b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  intro D; dsimp only [D]
  unfold mdIndiffCoupledFrom indiffRealFixed
  simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind]
  by_cases hab : b = a
  · subst hab; rw [PMF.pure_apply_self, one_mul]
    set p := (mdIndiffPhase2All iv pf pfInv st.hQueries).run st
    have hmap : (∑' st', if (b, st') ∈ (p.map fun (_, s) => (b, s)).support ∧
          mdIndiffConsistent iv pf f st' then
        (p.map fun (_, s) => (b, s)) (b, st') * (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) =
        ∑' x : Unit × MDIndiffCoupledState M H B,
          if x ∈ p.support ∧ mdIndiffConsistent iv pf f x.2 then
            p x * (Fintype.card H : ℝ≥0∞) ^ x.2.table.length else 0 := by
      rw [tsum_prod', tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu)]
      refine tsum_congr fun st' => ?_
      have hsupp : (b, st') ∈ (p.map fun (_, s) => (b, s)).support ↔ ((), st') ∈ p.support := by
        simp only [PMF.mem_support_map_iff, Prod.mk.injEq, true_and, Prod.exists, exists_eq_right]
        exact ⟨fun ⟨u, hu⟩ => Subsingleton.elim u () ▸ hu, fun h => ⟨(), h⟩⟩
      have happly : (p.map fun (_, s) => (b, s)) (b, st') = p ((), st') := by
        rw [PMF.map_apply, tsum_prod',
          tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu), tsum_eq_single st']
        · simp
        · intro s hs; simp [Ne.symm hs]
      rw [happly]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨hsupp.mp h1.1, h1.2⟩ h2
      · exact absurd ⟨hsupp.mpr h2.1, h2.2⟩ h1
      · rfl
    rw [hmap]
    exact mdPhase2All_weighted hpf hpfInv f st.hQueries st hc
      hc.2.1.hQueries_in_cache hc.2.1.pending_in_hQueries
  · rw [PMF.pure_apply_of_ne _ _ hab, zero_mul]
    refine le_of_eq (tsum_eq_zero_iff.mpr fun st' => ?_)
    split_ifs with h
    · exfalso; have := h.1; simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at this
      obtain ⟨_, _, hba, _⟩ := this; exact hab hba.symm
    · rfl

open Classical in
private theorem mdCoupled_weighted_push {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (q : ℕ ⊕ (M ⊕ (H × B)))
    (cont : probOracleSpec (IndiffSpec M H (H × B) H) q →
      ProbOracleComp (IndiffSpec M H (H × B) H) Bool)
    (st : MDIndiffCoupledState M H B) :
    let D : ProbOracleComp (IndiffSpec M H (H × B) H) Bool := query q >>= cont
    (∑' st' : MDIndiffCoupledState M H B,
        if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv D st).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv D st (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length
        else 0) ≤
      ∑' y, mdIndiffPhase1Handler iv pfInv q st y *
        (∑' st' : MDIndiffCoupledState M H B,
          if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
              mdIndiffConsistent iv pf f st' then
            mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
              (Fintype.card H : ℝ≥0∞) ^ st'.table.length
          else 0) := by
  intro D
  have heq : mdIndiffCoupledFrom iv pf pfInv D st =
      (mdIndiffPhase1Handler iv pfInv q st).bind fun y =>
        mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 := by
    dsimp only [D]
    simp [mdIndiffCoupledFrom, PMF.monad_bind_eq_bind, PMF.bind_bind]; rfl
  rw [heq]
  calc _ ≤ ∑' st', ∑' y, mdIndiffPhase1Handler iv pfInv q st y *
            (if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
                mdIndiffConsistent iv pf f st' then
              mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
                (Fintype.card H : ℝ≥0∞) ^ st'.table.length
            else 0) := by
          refine tsum_le_tsum fun st' => ?_
          split_ifs with hst'
          · rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            refine tsum_le_tsum fun y => ?_
            by_cases hmem : (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support
            · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hmem, hst'.2⟩ h, mul_assoc]
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, mul_zero, zero_mul]; exact zero_le
          · exact zero_le
    _ = _ := by rw [tsum_comm]; exact tsum_congr fun y => ENNReal.tsum_mul_left

open Classical in
private theorem mdCoupled_weighted_draw {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (cont : H → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (y0 : H) (F : H → MDIndiffCoupledState M H B)
    (hbad_kill : ∀ y, y ≠ y0 → ∀ st',
      (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y) (F y)).support →
      ¬mdIndiffConsistent iv pf f st')
    (hgood : (F y0).bad = false →
      mdIndiffConsistent iv pf f (F y0) ∧
        (F y0).table.length + mdIndiffPending iv pf (F y0) =
          st.table.length + mdIndiffPending iv pf st + 1)
    (ih : ∀ s', mdIndiffConsistent iv pf f s' →
      (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y0) s').support ∧
          mdIndiffConsistent iv pf f st' then
        mdIndiffCoupledFrom iv pf pfInv (cont y0) s' (b, st') *
          (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y0) b *
        (Fintype.card H : ℝ≥0∞) ^ (s'.table.length + mdIndiffPending iv pf s')) :
    (∑' y : H × MDIndiffCoupledState M H B,
        ((PMF.uniformOfFintype H).map fun v => (v, F v)) y *
          (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
              mdIndiffConsistent iv pf f st' then
            mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
              (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y0) b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hcard_inv : (Fintype.card H : ℝ≥0∞)⁻¹ * (Fintype.card H : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rw [tsum_eq_single (y0, F y0)]
  · by_cases hb : (F y0).bad = false
    · obtain ⟨hcons', hlen'⟩ := hgood hb
      have hm : ((PMF.uniformOfFintype H).map fun v => (v, F v)) (y0, F y0) =
          (Fintype.card H : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single y0]; · simp
        · intro v hv; simp [Ne.symm hv]
      rw [hm]
      exact (mul_le_mul_of_nonneg_left (ih (F y0) hcons') zero_le).trans_eq (by
        rw [hlen', pow_succ', mul_left_comm, ← mul_assoc (Fintype.card H : ℝ≥0∞)⁻¹,
          hcard_inv, one_mul])
    · have hbt : (F y0).bad = true := Bool.eq_true_of_not_eq_false hb
      rw [tsum_eq_zero_iff.mpr fun st' => by
        split_ifs with h'
        · exfalso; have hst'b := h'.2.1
          rw [(mdIndiffCoupled_run_mono iv pf pfInv _ _ st' b h'.1).1 hbt] at hst'b
          exact Bool.noConfusion hst'b
        · rfl, mul_zero]; exact zero_le
  · intro x hx
    by_cases hmem : x ∈ ((PMF.uniformOfFintype H).map fun v => (v, F v)).support
    · rw [PMF.mem_support_map_iff] at hmem; obtain ⟨v, _, rfl⟩ := hmem
      rw [tsum_eq_zero_iff.mpr fun st' => by
        split_ifs with h'
        · exact absurd h'.2 (hbad_kill v (fun heq => hx (by subst heq; rfl)) st' h'.1)
        · rfl, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]

private theorem mdStepLeafMiss_good {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf) (f : H × B → H)
    {p : H × B} {st : MDIndiffCoupledState M H B} (hc : mdIndiffConsistent iv pf f st)
    {pref : List B} {m : M} (hlu : st.table.lookup p = none) (htr : st.tree p.1 = some pref)
    (hpfm : pf m = pref ++ [p.2]) (hcm : st.cacheF.lookup m = none)
    (hb : (mdIndiffStepLeafMiss st p m (f p)).bad = false) :
    mdIndiffConsistent iv pf f (mdIndiffStepLeafMiss st p m (f p)) ∧
      (mdIndiffStepLeafMiss st p m (f p)).table.length +
        mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m (f p)) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hfp_eval : mdEval f iv (pf m) = f p := by
    rw [hpfm, mdEval_concat, mdIndiffWalk_eq_some_mdEval hc.2.2.1 (hc.2.1.tree_walk p.1 pref htr)]
  have hleaf := mdIndiffGoodInv_cons_leaf hpf hc.2.1 hlu htr hpfm
    (y := f p) (cf' := (m, f p) :: st.cacheF)
    (List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq),
      hc.2.1.cacheF_nodup⟩)
    (by simp) (fun m' hne => by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne])
  have hp : mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m (f p)) =
      mdIndiffPending iv pf st := by
    unfold mdIndiffPending mdIndiffStepLeafMiss
    simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    congr 1; exact List.filter_congr fun q hq => by
      rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))]
  exact ⟨⟨hb, hleaf.1,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hc.2.2.1 e),
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hfp_eval) (hc.2.2.2 e)⟩,
    by rw [hp]; simp [mdIndiffStepLeafMiss]; omega⟩

open Classical in
private theorem mdCoupled_weighted_P_leaf {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (b : Bool) (p : H × B) (cont : H → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (pref : List B) (m : M) (hlu : st.table.lookup p = none) (htr : st.tree p.1 = some pref)
    (hi : pfInv (pref ++ [p.2]) = some m)
    (ih : ∀ a s', mdIndiffConsistent iv pf f s' →
      (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont a) s').support ∧
          mdIndiffConsistent iv pf f st' then
        mdIndiffCoupledFrom iv pf pfInv (cont a) s' (b, st') *
          (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont a) b *
        (Fintype.card H : ℝ≥0∞) ^ (s'.table.length + mdIndiffPending iv pf s')) :
    (∑' y, mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st y *
        (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (f p)) b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hpfm : pf m = pref ++ [p.2] := (hpfInv _ _).mp hi
  have hfp_eval : mdEval f iv (pf m) = f p := by
    rw [hpfm, mdEval_concat, mdIndiffWalk_eq_some_mdEval hc.2.2.1 (hc.2.1.tree_walk p.1 pref htr)]
  cases hcm : st.cacheF.lookup m with
  | some y =>
    have hyeq : f p = y := hfp_eval.symm.trans (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm))
    have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
        PMF.pure (y, { st with table := (p, y) :: st.table }) := by
      simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm]
    rw [hstep, tsum_eq_single (y, { st with table := (p, y) :: st.table })]
    · rw [PMF.pure_apply_self, one_mul, hyeq]
      have hleaf := mdIndiffGoodInv_cons_leaf hpf hc.2.1 hlu htr hpfm hc.2.1.cacheF_nodup
        hcm (fun _ _ => rfl)
      have hpend := mdIndiffPending_leaf_hit (st := st)
        (st' := { st with table := (p, y) :: st.table })
        rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
      have hcons' : mdIndiffConsistent iv pf f { st with table := (p, y) :: st.table } :=
        ⟨hc.1, hleaf.1,
          fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hyeq) (hc.2.2.1 e), hc.2.2.2⟩
      have hlen : ({ st with table := (p, y) :: st.table }).table.length +
          mdIndiffPending iv pf { st with table := (p, y) :: st.table } =
          st.table.length + mdIndiffPending iv pf st := by simp; omega
      rw [← hlen]; exact ih y _ hcons'
    · intro x hx; rw [PMF.pure_apply_of_ne _ _ hx, zero_mul]
  | none =>
    have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
        (PMF.uniformOfFintype H).map fun v => (v, mdIndiffStepLeafMiss st p m v) := by
      simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm]
    rw [hstep]
    exact mdCoupled_weighted_draw f b cont st (f p) _
      (fun v hv st' hmem hcons =>
        hv (hcons.2.2.1 _ ((mdIndiffCoupled_run_mono iv pf pfInv _ _ st' b hmem).2.1 _
          List.mem_cons_self)).symm)
      (mdStepLeafMiss_good hpf f hc hlu htr hpfm hcm) (ih (f p))

private theorem mdStepNonLeaf_good {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) {p : H × B} {st : MDIndiffCoupledState M H B}
    (hc : mdIndiffConsistent iv pf f st) (hlu : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hb : (st.bad || mdIndiffTouchedBool iv st.table (f p)) = false) :
    mdIndiffConsistent iv pf f (mdIndiffStepOnTree iv st p (f p)) ∧
      (mdIndiffStepOnTree iv st p (f p)).table.length +
        mdIndiffPending iv pf (mdIndiffStepOnTree iv st p (f p)) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hfr : ¬mdIndiffTouched iv st.table (f p) := by
    rw [← mdIndiffTouchedBool_eq_true_iff]; simp [hc.1] at hb; simp [hb]
  have hp := mdPending_nonleaf_eq hpf hpfInv hc.2.1 hlu hnonleaf hfr
    (mdIndiffUpdateTree st.tree p (f p)) (st.bad || mdIndiffTouchedBool iv st.table (f p))
  exact ⟨⟨hb, mdIndiffGoodInv_cons_nonleaf hpf hpfInv hc.2.1 hlu hnonleaf hfr _,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hc.2.2.1 e),
    hc.2.2.2⟩, by simp [mdIndiffStepOnTree, hp]; omega⟩

open Classical in
private theorem mdCoupled_weighted_P {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (b : Bool) (p : H × B) (cont : H → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (ih : ∀ a s', mdIndiffConsistent iv pf f s' →
      (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont a) s').support ∧
          mdIndiffConsistent iv pf f st' then
        mdIndiffCoupledFrom iv pf pfInv (cont a) s' (b, st') *
          (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont a) b *
        (Fintype.card H : ℝ≥0∞) ^ (s'.table.length + mdIndiffPending iv pf s')) :
    (∑' y, mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st y *
        (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (f p)) b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  have hkill (F : H → MDIndiffCoupledState M H B) (ht : ∀ v, (p, v) ∈ (F v).table) :
      ∀ v, v ≠ f p → ∀ st',
        (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont v) (F v)).support →
        ¬mdIndiffConsistent iv pf f st' := fun v hv st' hmem hcons =>
    hv (hcons.2.2.1 _ ((mdIndiffCoupled_run_mono iv pf pfInv _ _ st' b hmem).2.1 _ (ht v))).symm
  cases hlu : st.table.lookup p with
  | some y =>
    have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [mdIndiffPhase1Handler, hlu]
    rw [hstep, tsum_eq_single (y, st)]
    · rw [PMF.pure_apply_self, one_mul, hc.2.2.1 _ (List.mem_of_lookup_eq_some hlu)]
      exact ih y st hc
    · intro x hx; rw [PMF.pure_apply_of_ne _ _ hx, zero_mul]
  | none =>
    cases htr : st.tree p.1 with
    | none =>
      have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
          (PMF.uniformOfFintype H).map fun v => (v, mdIndiffStepOffTree iv st p v) := by
        simp [mdIndiffPhase1Handler, hlu, htr]
      have heq_on : mdIndiffStepOffTree iv st p (f p) = mdIndiffStepOnTree iv st p (f p) := by
        simp [mdIndiffStepOffTree, mdIndiffStepOnTree, mdIndiffUpdateTree, htr]
      rw [hstep]
      exact mdCoupled_weighted_draw f b cont st (f p) _ (hkill _ fun _ => List.mem_cons_self)
        (fun hb => heq_on ▸ mdStepNonLeaf_good hpf hpfInv f hc hlu
          (fun _ h => by rw [htr] at h; simp at h) (by simpa [mdIndiffStepOffTree] using hb))
        (ih (f p))
    | some pref =>
      cases hi : pfInv (pref ++ [p.2]) with
      | none =>
        have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st =
            (PMF.uniformOfFintype H).map fun v => (v, mdIndiffStepOnTree iv st p v) := by
          simp [mdIndiffPhase1Handler, hlu, htr, hi]
        rw [hstep]
        exact mdCoupled_weighted_draw f b cont st (f p) _ (hkill _ fun _ => List.mem_cons_self)
          (fun hb => mdStepNonLeaf_good hpf hpfInv f hc hlu
            (fun _ h => by rw [htr] at h; cases h; exact hi)
            (by simpa [mdIndiffStepOnTree] using hb)) (ih (f p))
      | some m => exact mdCoupled_weighted_P_leaf hpf hpfInv f b p cont st hc pref m hlu htr hi ih

open Classical in
private theorem mdCoupled_weighted_H {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (m : M) (cont : H → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (ih : ∀ a s', mdIndiffConsistent iv pf f s' →
      (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont a) s').support ∧
          mdIndiffConsistent iv pf f st' then
        mdIndiffCoupledFrom iv pf pfInv (cont a) s' (b, st') *
          (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont a) b *
        (Fintype.card H : ℝ≥0∞) ^ (s'.table.length + mdIndiffPending iv pf s')) :
    (∑' y, mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st y *
        (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (mdEval f iv (pf m))) b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  cases hcm : st.cacheF.lookup m with
  | some z =>
    have hzeq : mdEval f iv (pf m) = z := hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)
    have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st =
        PMF.pure (z, { st with hQueries := m :: st.hQueries }) := by
      simp [mdIndiffPhase1Handler, hcm]
    rw [hstep, tsum_eq_single (z, { st with hQueries := m :: st.hQueries })]
    · rw [PMF.pure_apply_self, one_mul, hzeq]
      have hcons' : mdIndiffConsistent iv pf f { st with hQueries := m :: st.hQueries } :=
        ⟨hc.1, mdIndiffPhase1_preserves_goodInv_H (pfInv := pfInv) m st hc.2.1 z _
          (by simp [hstep]), hc.2.2.1, hc.2.2.2⟩
      simpa [mdIndiffPending] using ih z _ hcons'
    · intro y hy; rw [PMF.pure_apply_of_ne _ _ hy, zero_mul]
  | none =>
    have hstep : mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st =
        (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st m z) := by
      simp [mdIndiffPhase1Handler, hcm]
    rw [hstep]
    refine mdCoupled_weighted_draw f b cont st (mdEval f iv (pf m)) _
      (fun v hv st' hmem hcons =>
        hv (hcons.2.2.2 _ ((mdIndiffCoupled_run_mono iv pf pfInv _ _ st' b hmem).2.2 _
          List.mem_cons_self)).symm)
      (fun hb => ?_) (ih (mdEval f iv (pf m)))
    have hnone_m : mdIndiffWalk st.table iv (pf m) = none := by
      cases hw : mdIndiffWalk st.table iv (pf m) with
      | none => rfl
      | some v => have := hc.2.1.completed_eq_cache m v hw; simp [hcm] at this
    refine ⟨⟨hb, mdIndiffPhase1_preserves_goodInv_H (pfInv := pfInv) m st hc.2.1
      (mdEval f iv (pf m)) _
      (by rw [hstep, PMF.mem_support_map_iff]; exact ⟨_, by simp, rfl⟩),
      hc.2.2.1, fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · exact rfl
        · exact hc.2.2.2 e hr⟩,
      by simp [mdIndiffStepHMiss, mdIndiffPending, hnone_m]; omega⟩

open Classical in
private theorem mdCoupled_weighted_unif {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (n : ℕ) (cont : Fin (n + 1) → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (ih : ∀ i s', mdIndiffConsistent iv pf f s' →
      (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont i) s').support ∧
          mdIndiffConsistent iv pf f st' then
        mdIndiffCoupledFrom iv pf pfInv (cont i) s' (b, st') *
          (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont i) b *
        (Fintype.card H : ℝ≥0∞) ^ (s'.table.length + mdIndiffPending iv pf s')) :
    let D1 : ProbOracleComp (IndiffSpec M H (H × B) H) Bool := query (Sum.inl n) >>= cont
    (∑' y, mdIndiffPhase1Handler iv pfInv (.inl n) st y *
        (∑' st', if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  intro D1
  have hreal : indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b =
      ((ProbComp.unifOracle n).bind fun i =>
        indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont i)) b := by
    simp [D1, indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind]
  rw [hreal, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  have hstep : mdIndiffPhase1Handler iv pfInv (.inl n) st =
      (ProbComp.unifOracle n).map (·, st) := by
    simp only [mdIndiffPhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  rw [hstep, tsum_prod']
  refine tsum_le_tsum fun i => ?_
  rw [tsum_eq_single st]
  · have hm : ((ProbComp.unifOracle n).map (·, st)) (i, st) = ProbComp.unifOracle n i := by
      rw [PMF.map_apply, tsum_eq_single i]; · simp
      · intro j hj; simp [Ne.symm hj]
    rw [hm, mul_assoc]; exact mul_le_mul_of_nonneg_left (ih i st hc) zero_le
  · intro s hs
    have hz : ((ProbComp.unifOracle n).map (·, st)) (i, s) = 0 := by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun j => by simp [hs]
    simp [hz]

open Classical in
private theorem mdCoupled_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (D : IndiffDistinguisher M H (H × B) H) (b : Bool)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st) :
    (∑' st' : MDIndiffCoupledState M H B,
        if (b, st') ∈ (mdIndiffCoupledFrom iv pf pfInv D st).support ∧
            mdIndiffConsistent iv pf f st' then
          mdIndiffCoupledFrom iv pf pfInv D st (b, st') *
            (Fintype.card H : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f D b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction D using OracleComp.induction generalizing st with
  | pure a => exact mdCoupled_weighted_pure hpf hpfInv f a b st hc
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    refine (mdCoupled_weighted_push f b q cont st).trans ?_
    rcases q with n | (m | p)
    · exact mdCoupled_weighted_unif f b n cont st hc ih
    · let D1 : ProbOracleComp (IndiffSpec M H (H × B) H) Bool :=
        query (Sum.inr (Sum.inl m)) >>= cont
      have hreal : indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b =
          indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (mdEval f iv (pf m))) b := by
        simp [D1, indiffRealFixed, prefixFreeMDConstruction, interpret_bind, interpret_query,
          interpret_mdIter_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
      change _ ≤ indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b * _
      rw [hreal]; exact mdCoupled_weighted_H f b m cont st hc ih
    · let D1 : ProbOracleComp (IndiffSpec M H (H × B) H) Bool :=
        query (Sum.inr (Sum.inr p)) >>= cont
      have hreal : indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b =
          indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (f p)) b := by
        simp [D1, indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind,
          PMF.pure_bind]
      change _ ≤ indiffRealFixed (prefixFreeMDConstruction iv pf) f D1 b * _
      rw [hreal]; exact mdCoupled_weighted_P hpf hpfInv f b p cont st hc ih

end PrefixFreeMDWeighted

/-- Indifferentiability upper bound for prefix-free Merkle–Damgård (step after
[CoronDodisMalinaudPuniya2005]; unregistered): iterating any decodable prefix-free encoding `pf` is
indifferentiable from a random oracle via `simPrefixFreeMD`, with distinguishing advantage at most
`Q² / |H|` for any distinguisher of compression-call cost at most `Q`. -/
theorem prefixFreeMD_indifferentiable {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B] (iv : H)
    (pf : M → List B) (hpf : IsPrefixFreeEncoding pf)
    (pfInv : List B → Option M) (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (D : IndiffDistinguisher M H (H × B) H) (Q : ℕ)
    (hQ : D.CostBounded (mdIndiffCost pf) Q) :
    indiffAdvantage (prefixFreeMDConstruction iv pf) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card H := by
  unfold indiffAdvantage
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      (mdIndiffCoupledRun iv pf pfInv D).toOuterMeasure {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (H × B → H)).bind
          (fun f => indiffRealFixed (prefixFreeMDConstruction iv pf) f D)) b := by
    refine indiff_toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (H × B → H))
      (fun f => indiffRealFixed (prefixFreeMDConstruction iv pf) f D)
      (mdIndiffCoupledRun iv pf pfInv D) (fun s => s.bad = true)
      (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
      (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) ?_ ?_ b
    · intro b' s hsupp hgood
      have hinv := (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      exact indiff_one_le_card_pow_mul_extFuncs s.table hinv.table_nodup
    · intro f b'
      have hc0 : mdIndiffConsistent iv pf f (mdIndiffCoupledInit iv) :=
        ⟨rfl, mdIndiffGoodInv_init iv pf hpf, fun _ h => by simp [mdIndiffCoupledInit] at h,
          fun _ h => by simp [mdIndiffCoupledInit] at h⟩
      have hw := mdCoupled_weighted hpf hpfInv f D b' (mdIndiffCoupledInit iv) hc0
      have hp0 : (mdIndiffCoupledInit (M := M) (B := B) iv).table.length +
          mdIndiffPending iv pf (mdIndiffCoupledInit iv) = 0 := by
        simp [mdIndiffCoupledInit, mdIndiffPending]
      rw [hp0, pow_zero, mul_one] at hw
      refine (tsum_le_tsum fun s => ?_).trans hw
      split_ifs with h1 h2
      · exact le_rfl
      · by_cases hsupp : (b', s) ∈ (mdIndiffCoupledRun iv pf pfInv D).support
        · exact absurd ⟨hsupp, (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp
            (Bool.eq_false_iff.mpr h1.1)).2 f h1.2⟩ h2
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
      · exact zero_le
      · exact le_rfl
  have hdiff := indiff_abs_sub_le_of_good_le _ _ (mdIndiffCoupledRun iv pf pfInv D)
    (fun s => s.bad = true) (mdIndiffCoupledRun_map_fst iv pf pfInv D) hdom
  have hbad := mdIndiffCoupledRun_bad_le iv pf pfInv hQ
  have htop : ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  refine hdiff.trans ?_
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv] using
    ENNReal.toReal_mono htop hbad

/-! ### Instantiation with `Cslib.Crypto.PRF.stopBitEncode` -/

/-- Exact partial decoder for `Cslib.Crypto.PRF.stopBitEncode`: checks that every block except
the last ends in `false` and the last block ends in `true`. -/
@[expose] def stopBitDecode {n : ℕ} :
    List (BitString (n + 1)) → Option {m : List (BitString n) // m ≠ []}
  | [] => none
  | [x] => if x (Fin.last n) then some ⟨[Fin.init x], by simp⟩ else none
  | x :: y :: rest =>
    if !x (Fin.last n) then
      (stopBitDecode (y :: rest)).map fun m => ⟨Fin.init x :: m.val, by simp⟩
    else none

/-- `stopBitDecode` is an exact partial inverse to `stopBitEncode` on nonempty block lists. -/
theorem stopBitDecode_eq_some_iff {n : ℕ} (blks : List (BitString (n + 1)))
    (m : {m : List (BitString n) // m ≠ []}) :
    stopBitDecode blks = some m ↔ stopBitEncode m.val = blks := by
  induction blks generalizing m with
  | nil =>
    simp only [stopBitDecode, reduceCtorEq, false_iff]
    exact fun h => (isPrefixFreeEncoding_stopBitEncode n).ne_nil m h
  | cons x rest ih =>
    cases rest with
    | nil =>
      constructor
      · intro h; simp only [stopBitDecode] at h
        split_ifs at h with hx
        · simp only [Option.some.injEq] at h; subst h
          simp [stopBitEncode, ← hx, Fin.snoc_init_self]
      · intro h; rcases m with ⟨ms, hms⟩
        cases ms with
        | nil => exact absurd rfl hms
        | cons a rest' =>
          cases rest' with
          | nil =>
            simp only [stopBitEncode, List.cons.injEq, and_true] at h; subst h
            simp [stopBitDecode, Fin.snoc_last, Fin.init_snoc]
          | cons b rest'' =>
            simp only [stopBitEncode, List.cons.injEq] at h
            exact absurd h.2 ((isPrefixFreeEncoding_stopBitEncode n).ne_nil ⟨b :: rest'', by simp⟩)
    | cons y rest' =>
      constructor
      · intro h; simp only [stopBitDecode] at h
        split_ifs at h with hx
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨m', hm', rfl⟩ := h
          have heq := (ih m').mp hm'
          rcases m' with ⟨ms', hms'⟩
          cases ms' with
          | nil => exact absurd rfl hms'
          | cons b bs =>
            simp only [Bool.not_eq_true'] at hx
            simp [stopBitEncode, ← hx, Fin.snoc_init_self, heq]
      · intro h; rcases m with ⟨ms, hms⟩
        cases ms with
        | nil => exact absurd rfl hms
        | cons a rest'' =>
          cases rest'' with
          | nil => simp [stopBitEncode] at h
          | cons b bs =>
            simp only [stopBitEncode, List.cons.injEq] at h
            obtain ⟨hx, hrest⟩ := h; subst hx
            have hdec := (ih ⟨b :: bs, by simp⟩).mpr hrest
            simp [stopBitDecode, Fin.snoc_last, Fin.init_snoc, hdec]

/-- Cost function counting hash queries (`H`) in an indifferentiability distinguisher. -/
@[expose] def mdIndiffCountH {HQuery PQuery : Type} : ℕ ⊕ (HQuery ⊕ PQuery) → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- Cost function counting primitive queries (`P`) in an indifferentiability distinguisher. -/
@[expose] def mdIndiffCountP {HQuery PQuery : Type} : ℕ ⊕ (HQuery ⊕ PQuery) → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- Query predicate bounding the block length of every non-empty payload hash query by `L`. -/
@[expose] def mdIndiffPayloadLenLe {n : ℕ} {PQuery : Type} (L : ℕ) :
    ℕ ⊕ ({m : List (BitString n) // m ≠ []} ⊕ PQuery) → Prop
  | .inr (.inl m) => m.val.length ≤ L
  | _ => True

/-- Stop-bit-encoded prefix-free Merkle–Damgård indifferentiability upper bound (unregistered
instantiation of `prefixFreeMD_indifferentiable` with `stopBitEncode`): for any distinguisher making
at most `qH` hash queries of at most `L` payload blocks each and at most `qF` compression queries
(`Q = qH * L + qF`), the distinguishing advantage is at most `(qH * L + qF)² / |H|`. -/
theorem prefixFreeMD_stopBitEncode_indifferentiable {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H)
    (D : IndiffDistinguisher {m : List (BitString n) // m ≠ []} H
      (H × BitString (n + 1)) H)
    (qH L qF : ℕ)
    (hH : IsCostBounded mdIndiffCountH D qH)
    (hLen : QueriesSatisfy (mdIndiffPayloadLenLe L) D)
    (hF : IsCostBounded mdIndiffCountP D qF) :
    indiffAdvantage
      (prefixFreeMDConstruction iv
        (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (H × BitString (n + 1)) H)
      (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
      (simPrefixFreeMD iv stopBitDecode) D ≤
      ((qH * L + qF : ℕ) : ℝ) ^ 2 / Fintype.card H := by
  have hcostH : IsCostBounded
      (fun q : ℕ ⊕ ({m : List (BitString n) // m ≠ []} ⊕ (H × BitString (n + 1))) =>
        match q with | .inr (.inl m) => (stopBitEncode m.val).length | _ => 0) D (qH * L) := by
    clear hF
    induction hH with
    | pure a n => exact .pure a (n * L)
    | liftBind q cont k _ ih =>
      obtain ⟨hql, hcontl⟩ := QueriesSatisfy.liftBind_iff.mp hLen
      rcases q with r | (m | p)
      · exact IsCostBounded.liftBind (Sum.inl r) cont (k * L)
          fun a => ih a (by simpa using hcontl a)
      · have hml : (stopBitEncode m.val).length ≤ L := by simpa [mdIndiffPayloadLenLe] using hql
        have hstep := IsCostBounded.liftBind
          (cost := fun q : ℕ ⊕ ({m : List (BitString n) // m ≠ []} ⊕ (H × BitString (n + 1))) =>
            match q with | .inr (.inl m) => (stopBitEncode m.val).length | _ => 0)
          (Sum.inr (Sum.inl m)) cont (k * L) fun a => ih a (by simpa using hcontl a)
        exact hstep.mono (by simp only [mdIndiffCountH, Nat.add_mul, Nat.one_mul]; omega)
      · exact IsCostBounded.liftBind (Sum.inr (Sum.inr p)) cont (k * L)
          fun a => ih a (by simpa using hcontl a)
  have hQ : D.CostBounded
      (mdIndiffCost (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (qH * L + qF) := by
    refine (hcostH.add hF).of_le fun q => ?_
    rcases q with r | (m | p) <;> simp [mdIndiffCost, mdIndiffCountP]
  exact prefixFreeMD_indifferentiable iv _ (isPrefixFreeEncoding_stopBitEncode n)
    stopBitDecode stopBitDecode_eq_some_iff D (qH * L + qF) hQ

end Cslib.Crypto
