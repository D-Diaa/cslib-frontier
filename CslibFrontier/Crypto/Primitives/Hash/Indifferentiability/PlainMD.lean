/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic
public import CslibFrontier.Crypto.Computational.MerkleDamgard
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Plain Merkle–Damgård Length-Extension Attack

This module formalizes Merkle–Damgård iteration (`mdIter`, `mdEval`), bridges it to
`Cslib.Crypto.merkleDamgardChain`, and proves the non-indifferentiability lower bound against plain
(non-prefix-free) Merkle–Damgård over a random compression function (after
[CoronDodisMalinaudPuniya2005]).

The explicit distinguisher `mdIndiffLenExtDistinguisher` samples a **uniformly random** first
block `m₁ ← U_B`, queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs
`decide (h₂ = h₂')`. Sampling `m₁` uniformly prevents any simulator from hardcoding `m₁`, yielding
the universal lower bound `1 - qS / |B| - 1 / |H|` against every `qS`-query simulator.

## Scope

* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted.

## Main definitions

* `Cslib.Crypto.mdIter`, `Cslib.Crypto.mdEval`: oracle and functional Merkle–Damgård iteration.
* `Cslib.Crypto.mdIndiffLenExtDistinguisher`: randomized length-extension distinguisher.

## Main results

* `Cslib.Crypto.mdEval_eq_merkleDamgardChain`: exact agreement with
  `Cslib.Crypto.merkleDamgardChain`.
* `Cslib.Crypto.mdIndiffLenExt_real_eq_pure_true`: real-world acceptance probability is `1`.
* `Cslib.Crypto.plainMD_not_indifferentiable`: length-extension lower bound
  `1 - qS / |B| - 1 / |H|` against any `qS`-query simulator.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Merkle–Damgård iteration and bridge to `Cslib.Crypto.merkleDamgardChain` -/

/-- Oracle-level Merkle–Damgård iteration starting from `iv` over a list of blocks. -/
@[expose] def mdIter {H B : Type} (iv : H) : List B → OracleComp (fun _ : H × B => H) H
  | [] => pure iv
  | b :: bs => do
    let h ← OracleComp.query (iv, b)
    mdIter h bs

/-- Deterministic Merkle–Damgård fold for a fixed compression function `f : H × B → H`. -/
@[expose] def mdEval {H B : Type} (f : H × B → H) (iv : H) (bs : List B) : H :=
  bs.foldl (fun h b => f (h, b)) iv

@[simp] theorem mdEval_nil {H B : Type} (f : H × B → H) (iv : H) : mdEval f iv [] = iv := rfl

@[simp] theorem mdEval_cons {H B : Type} (f : H × B → H) (iv : H) (b : B) (bs : List B) :
    mdEval f iv (b :: bs) = mdEval f (f (iv, b)) bs := rfl

theorem mdEval_concat {H B : Type} (f : H × B → H) (iv : H) (bs : List B) (b : B) :
    mdEval f iv (bs ++ [b]) = f (mdEval f iv bs, b) :=
  List.foldl_concat _ _ _ _

/-- Interpreting `mdIter iv bs` against a deterministic compression function `f` yields
`PMF.pure (mdEval f iv bs)`. -/
theorem interpret_mdIter_pure {H B : Type} (f : H × B → H) (iv : H) (bs : List B) :
    interpret (fun p => PMF.pure (f p)) (mdIter iv bs) = PMF.pure (mdEval f iv bs) := by
  induction bs generalizing iv with
  | nil => rfl
  | cons b bs ih =>
    simp only [mdIter, mdEval_cons, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ih]

/-- Bridge between `mdEval` on `BitString n` and `Cslib.Crypto.merkleDamgardChain`. -/
theorem mdEval_eq_merkleDamgardChain {n : ℕ}
    (h : List Bool → List Bool → List Bool) (k : List Bool)
    (f : BitString n × BitString n → BitString n)
    (hagree : ∀ x y : BitString n, List.ofFn (f (x, y)) = h k (List.ofFn x ++ List.ofFn y))
    (iv : BitString n) (bs : List (BitString n)) :
    List.ofFn (mdEval f iv bs) =
      Cslib.Crypto.merkleDamgardChain h k (List.ofFn iv) (bs.map List.ofFn) := by
  induction bs generalizing iv with
  | nil => rfl
  | cons b bs ih =>
    simp only [mdEval_cons, List.map_cons, Cslib.Crypto.merkleDamgardChain_cons, ← hagree, ih]

/-! ### Plain Merkle–Damgård Length-Extension Attack -/

/-- Randomized length-extension distinguisher for plain Merkle–Damgård: samples `m₁ ← U_B`
uniformly at random, queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs
`decide (h₂ = h₂')`. Sampling `m₁` uniformly prevents any simulator from hardcoding `m₁`. -/
@[expose] noncomputable def mdIndiffLenExtDistinguisher {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    ProbOracleComp (IndiffSpec (List B) H (H × B) H) Bool := do
  let m₁ ← ProbOracleComp.sample (ProbComp.uniform B)
  let h₁ ← indiffQueryH [m₁]
  let h₂ ← indiffQueryP (h₁, m₂)
  let h₂' ← indiffQueryH [m₁, m₂]
  return decide (h₂ = h₂')

/-- In the real world `(mdIter iv, f)`, `mdIndiffLenExtDistinguisher` always outputs `true`. -/
theorem mdIndiffLenExt_real_eq_pure_true {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₂ : B) :
    indiffRealGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
      (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle]
  have hfixed (f : H × B → H) :
      indiffRealFixed (mdIter iv) f (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
    unfold indiffRealFixed mdIndiffLenExtDistinguisher
    simp only [interpret_bind, ProbOracleComp.interpret_sample, indiffQueryH, indiffQueryP,
      ProbOracleComp.interpret_query, interpret_mdIter_pure,
      interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hsam : interpret ProbComp.unifOracle (ProbComp.uniform B) = PMF.uniformOfFintype B := by
      rw [← OracleComp.evalWith_eq_interpret, ← ProbComp.eval, ProbComp.eval_uniform]
    rw [hsam]
    have hall : (fun m₁ : B => PMF.pure (decide (f (mdEval f iv [m₁], m₂) =
        mdEval f iv [m₁, m₂]))) = fun _ => PMF.pure true := by
      funext m₁; simp [mdEval]
    rw [hall]; exact PMF.bind_const _ _
  simp [hfixed]

section PlainMDLowerBound

private abbrev LenExtState (H B : Type) := RandomOracle.Cache (fun _ : List B => H) × Bool

private noncomputable def lenExtH1 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) :
    (q : ℕ ⊕ List B) → StateT (LenExtState H B) PMF (probOracleSpec (fun _ : List B => H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr q => fun (c, hit) =>
      if q = [m₁] then PMF.pure (h₁, (c, true))
      else (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q c).map
        fun (y, c') => (y, (c', hit || decide (q = [m₁, m₂])))

private noncomputable def lenExtH2 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) :
    (q : ℕ ⊕ List B) → StateT (LenExtState H B) PMF (probOracleSpec (fun _ : List B => H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr q => fun (c, hit) =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q c).map
        fun (y, c') => (y, (c', hit || decide (q = [m₁] ∨ q = [m₁, m₂])))

private noncomputable def lenExtBaseHandler {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] :
    (q : ℕ ⊕ List B) → StateT (RandomOracle.Cache (fun _ : List B => H)) PMF
      (probOracleSpec (fun _ : List B => H) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))

private theorem lenExtH1_map_state {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) (prog : ProbOracleComp (fun _ : List B => H) α) :
    ((interpret (lenExtH1 m₁ m₂ h₁) prog).run (fun _ => none, false)).map
        (fun (a, st) => (a, Function.update st.1 [m₁] (some h₁))) =
      (interpret lenExtBaseHandler prog).run (Function.update (fun _ => none) [m₁] (some h₁)) := by
  refine run_interpret_map_state (lenExtH1 m₁ m₂ h₁) lenExtBaseHandler
    (fun st => Function.update st.1 [m₁] (some h₁)) (fun q ⟨c, hit⟩ => ?_) prog _
  cases q with
  | inl n =>
    simp [lenExtH1, lenExtBaseHandler, StateT.lift, PMF.map]
  | inr q =>
    by_cases hq : q = [m₁]
    · subst hq
      simp [lenExtH1, lenExtBaseHandler, RandomOracle.answer, PMF.pure_map]
    · simp only [lenExtH1, lenExtBaseHandler, hq, ↓reduceIte,
        RandomOracle.answer, Function.update_of_ne hq]
      cases hc : c q with
      | none =>
        simp only [PMF.map_comp, Function.comp_def]
        congr 1 with y : 1
        exact Prod.ext rfl (Function.update_comm hq _ _ c)
      | some y => simp [PMF.pure_map]

private theorem lenExt_identicalUntilBad {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) :
    IdenticalUntilBad (lenExtH1 m₁ m₂ h₁) (lenExtH2 m₁ m₂) (fun st => st.2 = true) where
  agree := by
    rintro (n | q) ⟨c, hit⟩ hhit a ⟨c', hit'⟩ hhit'
    · rfl
    · obtain rfl : hit = false := Bool.eq_false_iff.mpr hhit
      obtain rfl : hit' = false := Bool.eq_false_iff.mpr hhit'
      by_cases h1 : q = [m₁]
      · simp [lenExtH1, lenExtH2, h1, PMF.map_apply]
      · by_cases h2 : q = [m₁, m₂]
        · simp [lenExtH1, lenExtH2, h2, PMF.map_apply]
        · simp [lenExtH1, lenExtH2, h1, h2]
  absorb_first := by
    rintro (n | q) ⟨c, _⟩ rfl ⟨a, c', hit'⟩ hp
    · simp only [lenExtH1, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, _, _, rfl⟩ := hp; rfl
    · by_cases h1 : q = [m₁]
      · simp only [lenExtH1, h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
        exact hp.2.2
      · simp only [lenExtH1, h1, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq,
          Bool.true_or] at hp
        obtain ⟨_, _, _, _, rfl⟩ := hp; rfl
  absorb_second := by
    rintro (n | q) ⟨c, _⟩ rfl ⟨a, c', hit'⟩ hp
    · simp only [lenExtH2, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, _, _, rfl⟩ := hp; rfl
    · simp only [lenExtH2, PMF.mem_support_map_iff, Prod.mk.injEq, Bool.true_or] at hp
      obtain ⟨_, _, _, _, rfl⟩ := hp; rfl

private theorem lenExtH2_none_of_good {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (prog : ProbOracleComp (fun _ : List B => H) α) {a : α}
    {c : RandomOracle.Cache (fun _ : List B => H)}
    (hmem : (a, (c, false)) ∈
      ((interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false)).support) :
    c [m₁, m₂] = none := by
  have hinv := run_interpret_invariant (lenExtH2 m₁ m₂)
    (fun st => st.2 = false → st.1 [m₁, m₂] = none) ?_ prog (fun _ => none, false) (fun _ => rfl)
    a (c, false) hmem
  · exact hinv rfl
  · rintro (n | q) ⟨c₀, hit₀⟩ h0 x ⟨c₁, hit₁⟩ hp h1
    · simp only [lenExtH2, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, _, rfl, rfl⟩ := hp; exact h0 h1
    · simp only [lenExtH2, PMF.mem_support_map_iff, Prod.mk.injEq] at hp
      obtain ⟨⟨y, c'⟩, hy, -, rfl, hhit⟩ := hp
      dsimp only at h1
      rw [h1] at hhit
      have hhit0 : hit₀ = false := by
        cases hit₀ with
        | false => rfl
        | true => simp at hhit
      have hne : q ≠ [m₁, m₂] := by intro heq; simp [heq] at hhit
      cases hc₀ : c₀ q with
      | some v =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc₀, PMF.mem_support_pure_iff] at hy
        cases hy; exact h0 hhit0
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc₀, PMF.mem_support_map_iff] at hy
        obtain ⟨v, _, heq⟩ := hy; cases heq
        dsimp only
        rw [Function.update_of_ne (Ne.symm hne)]; exact h0 hhit0

private def lenExtTranscriptHit {H B : Type} [DecidableEq B] (m₁ m₂ : B)
    (tr : Transcript (probOracleSpec (fun _ : List B => H))) : Bool :=
  tr.any fun e => match e.1 with
    | .inl _ => false
    | .inr q => decide (q = [m₁] ∨ q = [m₁, m₂])

private theorem lenExt_withTranscript_eq_h2 {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (prog : ProbOracleComp (fun _ : List B => H) α) :
    ((interpret (withTranscript lenExtBaseHandler) prog).run (fun _ => none, [])).map
        (fun (a, st) => (a, (st.1, lenExtTranscriptHit m₁ m₂ st.2))) =
      (interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false) := by
  refine run_interpret_map_state (withTranscript lenExtBaseHandler) (lenExtH2 m₁ m₂)
    (fun st => (st.1, lenExtTranscriptHit m₁ m₂ st.2)) (fun q ⟨c, tr⟩ => ?_) prog _
  cases q with
  | inl n =>
    simp [withTranscript, lenExtBaseHandler, lenExtH2, StateT.lift, lenExtTranscriptHit, PMF.map]
  | inr q =>
    simp only [withTranscript, lenExtBaseHandler, lenExtH2, PMF.map_comp, Function.comp_def]
    congr 1 with ⟨y, c'⟩ : 1
    simp [lenExtTranscriptHit, Bool.or_comm]

private theorem lenExt_hit_prob_le {H B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (m₂ : B) (qS : ℕ) (tr : Transcript (probOracleSpec (fun _ : List B => H)))
    (htr : (tr.map fun e => match e.1 with | .inl _ => 0 | .inr _ => 1).sum ≤ qS) :
    (PMF.uniformOfFintype B).toOuterMeasure {m₁ | lenExtTranscriptHit m₁ m₂ tr = true} ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  let extract : (q : ℕ ⊕ List B) × probOracleSpec (fun _ : List B => H) q → Option B :=
    fun e => match e.1 with
      | .inl _ => none
      | .inr [x] => some x
      | .inr [x, y] => if y = m₂ then some x else none
      | .inr _ => none
  have hsub : (Finset.univ.filter fun m₁ : B =>
      m₁ ∈ {m₁ | lenExtTranscriptHit m₁ m₂ tr = true}) ⊆ (tr.filterMap extract).toFinset := by
    intro m₁ hm₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      lenExtTranscriptHit, List.any_eq_true] at hm₁
    obtain ⟨e, he, hhit⟩ := hm₁
    refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, ?_⟩)
    rcases e with ⟨n | q, r⟩
    · simp at hhit
    · simp only [decide_eq_true_eq] at hhit
      rcases hhit with rfl | rfl <;> simp [extract]
  have hlen : (tr.filterMap extract).length ≤
      (tr.map fun e => match e.1 with | .inl _ => 0 | .inr _ => 1).sum := by
    clear htr hsub
    induction tr with
    | nil => simp
    | cons e rest ih =>
      rcases e with ⟨n | q, r⟩
      · simp [extract, ih]
      · simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        cases extract ⟨.inr q, r⟩ <;> simp <;> omega
  exact_mod_cast (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (hlen.trans htr))

private theorem lenExt_avg_bad_le {H B α : Type} [Fintype H] [Nonempty H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B) (qS : ℕ)
    (prog : ProbOracleComp (fun _ : List B => H) α)
    (hprog : IsCostBounded (fun q : ℕ ⊕ List B => match q with | .inl _ => 0 | .inr _ => 1)
      prog qS) :
    ((PMF.uniformOfFintype B).bind fun m₁ =>
      ((interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false)).map fun x => x.2.2) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let runT := (interpret (withTranscript lenExtBaseHandler) prog).run (fun _ => none, [])
  have hmap (m₁ : B) :
      ((interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false)).map (fun x => x.2.2) =
        runT.map fun x => lenExtTranscriptHit m₁ m₂ x.2.2 := by
    rw [← lenExt_withTranscript_eq_h2 m₁ m₂ prog, PMF.map_comp]; rfl
  simp_rw [hmap]
  rw [PMF.bind_apply]
  have hswap :
      (∑' m₁ : B, PMF.uniformOfFintype B m₁ *
          (runT.map fun x => lenExtTranscriptHit m₁ m₂ x.2.2) true) =
        ∑' x, runT x *
          (PMF.uniformOfFintype B).toOuterMeasure
            {m₁ | lenExtTranscriptHit m₁ m₂ x.2.2 = true} := by
    simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
    conv_lhs => arg 1; ext m₁; rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m₁ => ?_
    by_cases h : lenExtTranscriptHit m₁ m₂ x.2.2 = true <;> simp [h, mul_comm]
  rw [hswap]
  calc _ ≤ ∑' x, runT x * ((qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ runT.support
        · exact mul_le_mul_of_nonneg_left
            (lenExt_hit_prob_le m₂ qS x.2.2 (hprog.transcript_cost_le lenExtBaseHandler hx)) zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hx]; simp
    _ = (∑' x, runT x) * ((qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) := ENNReal.tsum_mul_right
    _ = (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by rw [runT.tsum_coe, one_mul]

private theorem lenExt_good_sum_le {H B σ : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [DecidableEq B] (m₁ m₂ : B) (h₁ : H) (prog : ProbOracleComp (fun _ : List B => H) (H × σ)) :
    (∑' x : (H × σ) × LenExtState H B,
        if x.2.2 = false then
          ((interpret (lenExtH1 m₁ m₂ h₁) prog).run (fun _ => none, false)) x *
            ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂]
              (Function.update x.2.1 [m₁] (some h₁))).map fun y => decide (x.1.1 = y.1)) true
        else 0) ≤ (Fintype.card H : ℝ≥0∞)⁻¹ := by
  let r1 := (interpret (lenExtH1 m₁ m₂ h₁) prog).run (fun _ => none, false)
  let r2 := (interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false)
  have hiub := lenExt_identicalUntilBad m₁ m₂ h₁
  calc _ ≤ ∑' x, if x.2.2 = false then r1 x * (Fintype.card H : ℝ≥0∞)⁻¹ else 0 := by
        refine tsum_le_tsum fun ⟨a, c, hit⟩ => ?_
        cases hit
        · simp only [↓reduceIte]
          by_cases hmem : (a, c, false) ∈ r2.support
          · have hupd : Function.update c [m₁] (some h₁) [m₁, m₂] = none := by
              rw [Function.update_of_ne (by simp), lenExtH2_none_of_good m₁ m₂ prog hmem]
            have hnx : ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂]
                (Function.update c [m₁] (some h₁))).map fun y => decide (a.1 = y.1)) true =
                (Fintype.card H : ℝ≥0∞)⁻¹ := by
              simp only [RandomOracle.answer_of_none _ _ _ hupd, PMF.map_comp,
                Function.comp_def, PMF.map_apply]
              rw [tsum_eq_single a.1]
              · simp
              · intro y hy; simp [Ne.symm hy]
            rw [hnx]
          · rw [hiub.run_apply prog _ _ _ (by simp), (PMF.apply_eq_zero_iff _ _).mpr hmem]; simp
        · simp
    _ ≤ ∑' x, r1 x * (Fintype.card H : ℝ≥0∞)⁻¹ :=
        tsum_le_tsum fun x => by cases x.2.2 <;> simp
    _ = (∑' x, r1 x) * (Fintype.card H : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
    _ = (Fintype.card H : ℝ≥0∞)⁻¹ := by rw [r1.tsum_coe, one_mul]

private theorem lenExt_inner_ideal_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [DecidableEq B] (S : IndiffSimulator (List B) H (H × B) H) (m₁ m₂ : B) (h₁ : H) :
    (((interpret lenExtBaseHandler (S.sim (h₁, m₂) S.init)).run
        (Function.update (fun _ => none) [m₁] (some h₁))).bind fun x =>
      ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
        fun y => decide (x.1.1 = y.1))) true ≤
      (((interpret (lenExtH2 m₁ m₂) (S.sim (h₁, m₂) S.init)).run
          (fun _ => none, false)).map fun x => x.2.2) true +
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  let prog := S.sim (h₁, m₂) S.init
  let r1 := (interpret (lenExtH1 m₁ m₂ h₁) prog).run (fun _ => none, false)
  let r2 := (interpret (lenExtH2 m₁ m₂) prog).run (fun _ => none, false)
  let next : (H × S.State) × LenExtState H B → PMF Bool := fun x =>
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂]
      (Function.update x.2.1 [m₁] (some h₁))).map fun y => decide (x.1.1 = y.1)
  rw [← lenExtH1_map_state m₁ m₂ h₁ prog, PMF.bind_map]
  change (r1.bind next) true ≤ (r2.map fun x => x.2.2) true + (Fintype.card H : ℝ≥0∞)⁻¹
  have hiub := lenExt_identicalUntilBad m₁ m₂ h₁
  have hbad_eq : r1.toOuterMeasure {x | x.2.2 = true} = (r2.map fun x => x.2.2) true := by
    rw [hiub.bad_eq, PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun ⟨a, c, hit⟩ => ?_
    cases hit
    · rw [Set.indicator_of_notMem (by simp)]; simp
    · rw [Set.indicator_of_mem (show (a, c, true) ∈ {x | x.2.2 = true} from rfl)]
      simp only [↓reduceIte]; rfl
  rw [← hbad_eq, PMF.bind_apply, PMF.toOuterMeasure_apply]
  calc ∑' x, r1 x * next x true
      = (∑' x, if x.2.2 = true then r1 x * next x true else 0) +
          (∑' x, if x.2.2 = false then r1 x * next x true else 0) := by
        rw [← tsum_add]; exact tsum_congr fun x => by cases x.2.2 <;> simp
    _ ≤ (∑' x, Set.indicator {x | x.2.2 = true} (⇑r1) x) + (Fintype.card H : ℝ≥0∞)⁻¹ := by
        refine add_le_add (tsum_le_tsum fun x => ?_) (lenExt_good_sum_le m₁ m₂ h₁ prog)
        cases hx : x.2.2 with
        | false => simp [hx]
        | true =>
          have hmem : x ∈ {y : (H × S.State) × LenExtState H B | y.2.2 = true} := hx
          rw [Set.indicator_of_mem hmem]
          simp only [↓reduceIte]
          calc r1 x * next x true ≤ r1 x * 1 :=
                mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
            _ = r1 x := mul_one _

private theorem lenExt_ideal_eq {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (S : IndiffSimulator (List B) H (H × B) H) (m₂ : B) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) =
      (PMF.uniformOfFintype B).bind fun m₁ =>
        (PMF.uniformOfFintype H).bind fun h₁ =>
          ((interpret lenExtBaseHandler (S.sim (h₁, m₂) S.init)).run
            (Function.update (fun _ => none) [m₁] (some h₁))).bind fun x =>
              (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
                fun y => decide (x.1.1 = y.1) := by
  unfold indiffIdealGame mdIndiffLenExtDistinguisher
  dsimp only [indiffLazyUniformRO]
  rw [PMF.pure_bind]
  let h : (q : ℕ ⊕ (List B ⊕ (H × B))) →
      StateT (RandomOracle.Cache (fun _ : List B => H) × S.State) PMF
        (probOracleSpec (IndiffSpec (List B) H (H × B) H) q) :=
    sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (sumHandler
        (fun x st => (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) x st.1).map
          fun (y, f') => (y, (f', st.2)))
        (fun p st => ((interpret lenExtBaseHandler (S.sim p st.2)).run st.1).map
          fun ((r, s'), f') => (r, (f', s'))))
  change ((interpret h _).run (fun _ => none, S.init)).map Prod.fst = _
  rw [run_interpret_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  rw [ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform, PMF.bind_map]
  congr 1; funext m₁
  dsimp only [Function.comp_def]
  rw [run_interpret_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  simp only [indiffQueryH, ProbOracleComp.query, run_interpret_query]
  dsimp only [h, sumHandler]
  rw [RandomOracle.answer_of_none (fun _ : List B => PMF.uniformOfFintype H)
    (fun _ => none) [m₁] rfl, PMF.map_comp, PMF.bind_map]
  congr 1; funext h₁
  dsimp only [Function.comp_def]
  rw [run_interpret_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  simp only [indiffQueryP, ProbOracleComp.query, run_interpret_query]
  dsimp only [h, sumHandler]
  rw [PMF.bind_map]
  congr 1; funext x
  dsimp only [Function.comp_def]
  rw [run_interpret_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  simp only [run_interpret_query]
  dsimp only [h, sumHandler]
  simp only [run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_map,
    Function.comp_def]
  rfl

private theorem lenExt_ideal_true_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ) (hS : S.QueryBounded qS) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
  rw [lenExt_ideal_eq]
  calc _ ≤ ((PMF.uniformOfFintype B).bind fun m₁ =>
            (PMF.uniformOfFintype H).bind fun h₁ =>
              ((interpret (lenExtH2 m₁ m₂) (S.sim (h₁, m₂) S.init)).run
                (fun _ => none, false)).map fun x => x.2.2) true +
              (Fintype.card H : ℝ≥0∞)⁻¹ := by
          simp only [PMF.bind_apply]
          have hc1 : (Fintype.card H : ℝ≥0∞)⁻¹ =
              ∑' h₁ : H, PMF.uniformOfFintype H h₁ * (Fintype.card H : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          have hc : (Fintype.card H : ℝ≥0∞)⁻¹ =
              ∑' m₁ : B, PMF.uniformOfFintype B m₁ *
                ∑' h₁ : H, PMF.uniformOfFintype H h₁ * (Fintype.card H : ℝ≥0∞)⁻¹ := by
            rw [← hc1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [hc, ← tsum_add]
          refine tsum_le_tsum fun m₁ => ?_
          rw [← mul_add, ← tsum_add]
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun h₁ => ?_) zero_le
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (lenExt_inner_ideal_le S m₁ m₂ h₁) zero_le
    _ ≤ (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
          refine add_le_add ?_ le_rfl
          rw [PMF.bind_comm, PMF.bind_apply]
          calc _ ≤ ∑' h₁ : H, PMF.uniformOfFintype H h₁ *
                    ((qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) :=
                  tsum_le_tsum fun h₁ => mul_le_mul_of_nonneg_left
                    (lenExt_avg_bad_le m₂ qS _
                      ((hS (h₁, m₂) S.init).of_le fun q => by cases q <;> rfl)) zero_le
            _ = (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
                  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Unconditional length-extension distinguishing lower bound for plain Merkle–Damgård (step
after [CoronDodisMalinaudPuniya2005]; unregistered): against `mdIndiffLenExtDistinguisher m₂`,
every simulator `S` making at most `qS` queries to `F` has distinguishing advantage at least
`1 - qS / |B| - 1 / |H|`. -/
theorem plainMD_not_indifferentiable {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (iv : H) (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ) (hS : S.QueryBounded qS) :
    1 - (qS : ℝ) / Fintype.card B - 1 / Fintype.card H ≤
      indiffAdvantage (mdIter iv) (indiffEagerUniformFunc (H × B) H)
        (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) := by
  unfold indiffAdvantage
  rw [mdIndiffLenExt_real_eq_pure_true iv m₂]
  have hreal : (PMF.pure true true).toReal = 1 := by simp
  rw [hreal]
  have htop1 : (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have htop2 : (Fintype.card H : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hreal_le := ENNReal.toReal_le_add (lenExt_ideal_true_le m₂ S qS hS) htop1 htop2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv, ← one_div] at hreal_le
  have habs := le_abs_self (1 - (indiffIdealGame (indiffLazyUniformRO (List B) H) S
    (mdIndiffLenExtDistinguisher m₂) true).toReal)
  linarith

end PlainMDLowerBound

end Cslib.Crypto
