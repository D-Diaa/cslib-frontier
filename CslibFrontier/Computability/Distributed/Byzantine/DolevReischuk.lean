/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import Mathlib.Data.Finset.Card

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Dolev–Reischuk Message Lower Bound (`Ω(t²)`) for Byzantine Agreement and Broadcast

This module formalizes the `((t + 1) / 2) * (t / 2 + 1) = (t + 1) ^ 2 / 4` (`Ω(t²)`) honest
point-to-point message lower bound of [Dolev and Reischuk][DolevReischuk1985] for deterministic
synchronous authenticated Byzantine broadcast (`AuthProtocol`) and unauthenticated Byzantine
agreement (`Protocol`) against up to `t` faults on `n ≥ t + 2` processes. Both lower bounds use
only omission / silent-trace faults, without cryptographic or silence-on-false assumptions.

## Main definitions

* `Cslib.Distributed.Byzantine.silentTrace`: solo execution state of a process in `Protocol` when
  every other process delivers a designated `silent` message.
* `Cslib.Distributed.Byzantine.silentDecision`: round-`R` decision under `silentTrace`.
* `Cslib.Distributed.Byzantine.honestMessagesSent`: total non-`silent` point-to-point messages
  emitted by honest processes in `Protocol` over `R` rounds.
* `Cslib.Distributed.Byzantine.silentTraceAuth`: solo execution state of a non-dealer process in
  `AuthProtocol` when every other process delivers `[]`.
* `Cslib.Distributed.Byzantine.silentDecisionAuth`: round-`R` decision under `silentTraceAuth`.
* `Cslib.Distributed.Byzantine.honestAuthNonemptySends`: count of honest `(round, sender, target)`
  triples emitting at least one `SignedChain`.

## Main results

* `Cslib.Distributed.Byzantine.dolevReischuk_bound_eq_sq_div_four`: exact arithmetic identity
  `((t + 1) / 2) * (t / 2 + 1) = (t + 1) ^ 2 / 4`.
* `Cslib.Distributed.Byzantine.dolevReischuk_authBroadcast_message_lb` and
  `Cslib.Distributed.Byzantine.dolevReischuk_authBroadcast_sq_lb`: for any `[Nontrivial V]` and
  `AuthProtocol P V S dealer` solving authenticated broadcast against `t` faults on `n ≥ t + 2`
  processes, some unforgeable adversary of size `≤ t` forces at least `((t + 1) / 2) * (t / 2 + 1)`
  honest non-empty send events and signed chains.
* `Cslib.Distributed.Byzantine.dolevReischuk_byzantineAgreement_message_lb` and
  `Cslib.Distributed.Byzantine.dolevReischuk_byzantineAgreement_sq_lb`: analogous `Ω(t²)` honest
  non-`silent` message lower bounds for unauthenticated `Protocol P S M` solving Byzantine
  agreement on `n ≥ t + 2` processes.
* `Cslib.Distributed.Byzantine.dolevReischuk_vs_dolevStrong_tight`: pairs the `Ω(t²)` authenticated
  broadcast lower bound with `dolevStrong_correctMessagesSent_le` (`O(n²)`) on the same run.

## References

* [D. Dolev, R. Reischuk,
  *Bounds on information exchange for Byzantine agreement*][DolevReischuk1985]
* [D. Dolev, H. R. Strong,
  *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

/-! ### Arithmetic and combinatorial helpers -/

/-- Exact identity relating `((t + 1) / 2) * (t / 2 + 1)` to `(t + 1) ^ 2 / 4`. -/
theorem dolevReischuk_bound_eq_sq_div_four (t : ℕ) :
    ((t + 1) / 2) * (t / 2 + 1) = (t + 1) ^ 2 / 4 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    have hsq : (k + k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2, hsq]
    omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have hsq : (2 * k + 1 + 1) ^ 2 = 4 * ((k + 1) * (k + 1)) := by ring
    rw [h1, h2, hsq]
    omega

private lemma exists_subset_majority_bool {P : Type*}
    (U : Finset P) (f : P → Bool) {t : ℕ} (hU : t + 1 ≤ U.card) :
    ∃ (v_bad : Bool) (A : Finset P),
      A ⊆ U ∧ A.card = (t + 1) / 2 ∧ ∀ a ∈ A, f a = v_bad := by
  classical
  let Utrue := U.filter fun a => f a = true
  let Ufalse := U.filter fun a => f a = false
  have hpart : Utrue.card + Ufalse.card = U.card := by
    simpa [Utrue, Ufalse] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun a => f a = true)
  by_cases h : (t + 1) / 2 ≤ Utrue.card
  · obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq h
    refine ⟨true, A, hAU.trans (Finset.filter_subset _ _), hcard, ?_⟩
    intro a ha
    exact (Finset.mem_filter.1 (hAU ha)).2
  · have hfalse : (t + 1) / 2 ≤ Ufalse.card := by omega
    obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq hfalse
    refine ⟨false, A, hAU.trans (Finset.filter_subset _ _), hcard, ?_⟩
    intro a ha
    exact (Finset.mem_filter.1 (hAU ha)).2

private lemma exists_low_indegree_target {P : Type*} [Fintype P] [DecidableEq P]
    (A : Finset P) {R t : ℕ} (isSilent : ℕ → P → P → Prop)
    [∀ r j i, Decidable (isSilent r j i)]
    (hlt : (∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ A, ∑ i ∈ Finset.univ,
        if isSilent r j i then 0 else 1) < A.card * (t - A.card + 1)) :
    open Classical in
    ∃ a ∈ A, ((Finset.univ \ A).filter fun j =>
      ∃ r ∈ Finset.range R, ¬ isSilent r j a).card ≤ t - A.card := by
  let H : Finset P := Finset.univ \ A
  let S_of : P → Finset P := open Classical in
    fun a => H.filter fun j => ∃ r ∈ Finset.range R, ¬ isSilent r j a
  have hsum_S : ∑ a ∈ A, (S_of a).card ≤
      ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ, if isSilent r j i then 0 else 1 := by
    have hstep : ∀ a ∈ A, (S_of a).card ≤
        ∑ j ∈ H, ∑ r ∈ Finset.range R, if isSilent r j a then 0 else 1 := by
      intro a _
      calc (S_of a).card
          = ∑ _j ∈ S_of a, 1 := by simp
        _ ≤ ∑ j ∈ H, ∑ r ∈ Finset.range R, if isSilent r j a then 0 else 1 := by
            dsimp only [S_of]
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · obtain ⟨r, hrR, hrne⟩ := hj
              calc 1 = if isSilent r j a then 0 else 1 := by simp [hrne]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun r => if isSilent r j a then 0 else 1) (fun _ _ => Nat.zero_le _) hrR
            · exact Nat.zero_le _
    calc ∑ a ∈ A, (S_of a).card
        ≤ ∑ a ∈ A, ∑ j ∈ H, ∑ r ∈ Finset.range R, if isSilent r j a then 0 else 1 :=
          Finset.sum_le_sum hstep
      _ = ∑ j ∈ H, ∑ r ∈ Finset.range R, ∑ a ∈ A, if isSilent r j a then 0 else 1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ a ∈ A, if isSilent r j a then 0 else 1 :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ, if isSilent r j i then 0 else 1 :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => Nat.zero_le _
  have hsum_lt : ∑ a ∈ A, (S_of a).card < ∑ _a ∈ A, (t - A.card + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact lt_of_le_of_lt hsum_S hlt
  obtain ⟨a, ha, ha_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  exact ⟨a, ha, by dsimp only [S_of, H] at ha_lt; omega⟩

private lemma exists_honest_outside_insert {P : Type*} [Fintype P]
    {F : Finset P} {t : ℕ} (hF : F.card ≤ t) (ht : t + 2 ≤ Fintype.card P) (a : P) :
    ∃ h : P, h ≠ a ∧ h ∉ F := by
  classical
  have hins : (insert a F).card ≤ t + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hF 1)
  have hlt_n : (insert a F).card < (Finset.univ : Finset P).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (show 0 < (Finset.univ \ insert a F).card by finset_card)
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh
  exact ⟨h, hh.2.1, hh.2.2⟩

/-! ### Silent traces and message counting -/

section SilentAndCounting

variable {P S M : Type*} [DecidableEq P]

/-- Solo execution state of process `a` in `π` on input `input` when every other process `src ≠ a`
delivers `silent` in every round. Self-messages (`src = a`) are still delivered faithfully. -/
@[expose] def silentTrace (π : Protocol P S M) (silent : M) (a : P) (input : Bool) : ℕ → S
  | 0 => π.init a input
  | r + 1 => π.update r a (silentTrace π silent a input r)
      (fun src => if src = a then π.send r a (silentTrace π silent a input r) a else silent)

/-- Decision of process `a` after `R` rounds under `silentTrace`. -/
@[expose] def silentDecision (π : Protocol P S M) (silent : M) (a : P) (input : Bool)
    (R : ℕ) : Bool :=
  π.output a (silentTrace π silent a input R)

/-- Total non-`silent` point-to-point messages sent by honest processes `j ∉ F` over the first `R`
rounds of a `Protocol` execution. -/
@[expose] noncomputable def honestMessagesSent [Fintype P] (π : Protocol P S M) (silent : M)
    (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool) (R : ℕ) : ℕ :=
  open Classical in
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ,
    if π.send r j (π.state F adv x r j) i = silent then 0 else 1

/-- Solo execution state of a non-dealer process `a` in `AuthProtocol` when every other process
`src ≠ a` delivers `[]` (no signed chains) in every round. -/
@[expose] def silentTraceAuth {V : Type*} {dealer : P}
    (π : AuthProtocol P V S dealer) (a : P) : ℕ → S
  | 0 => π.initOther a
  | r + 1 => π.update r a (silentTraceAuth π a r)
      (fun src => if src = a then π.send r a (silentTraceAuth π a r) a else [])

/-- Decision of non-dealer process `a` after `R` rounds under `silentTraceAuth`. -/
@[expose] def silentDecisionAuth {V : Type*} {dealer : P}
    (π : AuthProtocol P V S dealer) (a : P) (R : ℕ) : V :=
  π.output a (silentTraceAuth π a R)

/-- Total `(round, sender, target)` triples with `round < R` and honest `sender ∉ F` in which at
least one signed chain is emitted (`send ... ≠ []`). -/
@[expose] def honestAuthNonemptySends {V : Type*} {dealer : P} [Fintype P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ,
    if (π.send r j (π.state F adv input r j) i).isEmpty then 0 else 1

/-- Every non-empty list emission contributes at most its length to `correctMessagesSent`. -/
theorem honestAuthNonemptySends_le_correctMessagesSent {V : Type*} {dealer : P} [Fintype P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R ≤ π.correctMessagesSent F adv input R := by
  unfold honestAuthNonemptySends AuthProtocol.correctMessagesSent
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun i _ => ?_
  cases h : π.send r j (π.state F adv input r j) i <;> simp

end SilentAndCounting

/-! ### Authenticated Broadcast `Ω(t²)` Lower Bound -/

section AuthBroadcastLB

variable {P V S : Type*} [Fintype P] [DecidableEq P] {dealer : P}

omit [Fintype P] in
private lemma state_erase_eq_silentTraceAuth (π : AuthProtocol P V S dealer)
    (U : Finset P) (hU : ∀ p, p ∈ U) {j : P} (hj : j ≠ dealer) (input₀ : V) :
    ∀ r, π.state (U.erase j) (fun _ _ _ => []) input₀ r j = silentTraceAuth π j r
  | 0 => by simp [AuthProtocol.state, silentTraceAuth, hj]
  | r + 1 => by
    simp only [AuthProtocol.state, silentTraceAuth]
    congr 1
    · exact state_erase_eq_silentTraceAuth π U hU hj input₀ r
    · funext src
      by_cases hsrc : src = j
      · rw [hsrc]
        simp [AuthProtocol.selectMsg, state_erase_eq_silentTraceAuth π U hU hj input₀ r]
      · simp [AuthProtocol.selectMsg, hsrc, hU src]

omit [Fintype P] in
private lemma silentTraceAuth_signers_eq (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    [Nonempty V] (U : Finset P) (hU : ∀ p, p ∈ U) {j : P} (hj : j ≠ dealer) :
    ∀ (r : ℕ) (dst : P) (c : SignedChain P V),
      c ∈ π.send r j (silentTraceAuth π j r) dst → ∀ k ∈ c.signers, k = j := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro dst c hc k hk
    by_contra hkj
    let v₀ : V := Classical.arbitrary V
    have hc' : c ∈ π.send r j (π.state (U.erase j) (fun _ _ _ => []) v₀ r j) dst := by
      rwa [state_erase_eq_silentTraceAuth π U hU hj v₀ r]
    obtain ⟨r', hr', src, c₀, hc₀, -, hk₀⟩ :=
      hws (U.erase j) (fun _ _ _ => []) v₀ r j dst c hc' k hk hkj
    by_cases hsrc : src = j
    · rw [hsrc] at hc₀
      have hc₀' : c₀ ∈ π.send r' j (silentTraceAuth π j r') j := by
        simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg,
          state_erase_eq_silentTraceAuth π U hU hj v₀ r'] using hc₀
      exact hkj (ih r' hr' j c₀ hc₀' k hk₀)
    · simp [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc, hU src] at hc₀

private def authSilentAdv (π : AuthProtocol P V S dealer) :
    ℕ → P → P → List (SignedChain P V) :=
  fun r p i => π.send r p (silentTraceAuth π p r) i

private def authIsolatedIn (π : AuthProtocol P V S dealer) (A : Finset P) (v_in : V)
    (R : ℕ) (a_star : P) : Finset P :=
  (Finset.univ \ A).filter fun j =>
    ∃ r ∈ Finset.range R, ¬ (π.send r j (π.state A (authSilentAdv π) v_in r j) a_star).isEmpty

private def authIsolatedSet (π : AuthProtocol P V S dealer) (A : Finset P) (v_in : V)
    (R : ℕ) (a_star : P) : Finset P :=
  insert dealer ((A.erase a_star) ∪ authIsolatedIn π A v_in R a_star)

private def authIsolatedAdv (π : AuthProtocol P V S dealer) (A : Finset P) (v_in : V)
    (R : ℕ) (a_star : P) : ℕ → P → P → List (SignedChain P V) :=
  fun r j i =>
    if r < R then
      if i = a_star then []
      else if j ∈ A.erase a_star then authSilentAdv π r j i
      else π.send r j (π.state A (authSilentAdv π) v_in r j) i
    else []

private lemma notMem_authIsolatedSet_self (π : AuthProtocol P V S dealer) (A : Finset P)
    (hAd : dealer ∉ A) (v_in : V) (R : ℕ) {a_star : P} (ha_star : a_star ∈ A) :
    a_star ∉ authIsolatedSet π A v_in R a_star := by
  intro hmem
  rcases Finset.mem_insert.1 hmem with h1 | h1
  · exact hAd (h1 ▸ ha_star)
  · rcases Finset.mem_union.1 h1 with h2 | h2
    · exact (Finset.mem_erase.1 h2).1 rfl
    · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 ha_star

private lemma mem_authIsolatedSet_of_mem_A (π : AuthProtocol P V S dealer) {A : Finset P}
    (v_in : V) (R : ℕ) {a_star p : P} (hpA : p ∈ A) (hpa : p ≠ a_star) :
    p ∈ authIsolatedSet π A v_in R a_star :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpa, hpA⟩))

omit [Fintype P] in
private lemma auth_silent_receivedAt_provenance (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    [Nonempty V] (U : Finset P) (hU : ∀ p, p ∈ U) {A : Finset P} (hAd : dealer ∉ A) (v_in : V) :
    ∀ (r : ℕ) (src dst : P) (c : SignedChain P V),
      c ∈ π.receivedAt A (authSilentAdv π) v_in r src dst → ∀ k ∈ c.signers,
        (k ∈ A ∧ ∃ r' ≤ r, ∃ dst' : P,
          ∃ c' ∈ π.send r' k (silentTraceAuth π k r') dst',
            c'.value = c.value ∧ k ∈ c'.signers) ∨
        (k ∉ A ∧ ∃ r' ≤ r, ∃ dst' : P,
          ∃ c' ∈ π.send r' k (π.state A (authSilentAdv π) v_in r' k) dst',
            c'.value = c.value ∧ k ∈ c'.signers) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro src dst c hrec k hk
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hrec
    split_ifs at hrec with hsrc
    · have hkj := silentTraceAuth_signers_eq π hws U hU
        (fun heq => hAd (heq ▸ hsrc)) r dst c hrec k hk
      subst hkj
      exact Or.inl ⟨hsrc, r, le_rfl, dst, c, hrec, rfl, hk⟩
    · by_cases hksrc : k = src
      · subst hksrc
        exact Or.inr ⟨hsrc, r, le_rfl, dst, c, hrec, rfl, hk⟩
      · obtain ⟨r₁, hr₁, src₁, c₀, hc₀, hval, hk₀⟩ :=
          hws A (authSilentAdv π) v_in r src dst c hrec k hk hksrc
        exact (ih r₁ hr₁ src₁ src c₀ hc₀ k hk₀).imp
          (fun ⟨hA, r', hr', d', c', hc', hv', hk'⟩ =>
            ⟨hA, r', hr'.trans hr₁.le, d', c', hc', hv'.trans hval, hk'⟩)
          (fun ⟨hA, r', hr', d', c', hc', hv', hk'⟩ =>
            ⟨hA, r', hr'.trans hr₁.le, d', c', hc', hv'.trans hval, hk'⟩)

private lemma auth_isolated_sim (π : AuthProtocol P V S dealer) (v_in : V) {R : ℕ}
    {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := authIsolatedSet π A v_in R a_star
    let adv₂ := authIsolatedAdv π A v_in R a_star
    ∀ r ≤ R,
      π.state F₂ adv₂ v_in r a_star = silentTraceAuth π a_star r ∧
      ∀ i ∉ F₂, i ≠ a_star → π.state F₂ adv₂ v_in r i = π.state A (authSilentAdv π) v_in r i := by
  intro F₂ adv₂ r hrR
  have ha_star_d : a_star ≠ dealer := fun heq => hAd (heq ▸ ha_star)
  have ha_star_not_F₂ : a_star ∉ F₂ := notMem_authIsolatedSet_self π A hAd v_in R ha_star
  induction r with
  | zero =>
    refine ⟨by simp [AuthProtocol.state, silentTraceAuth, ha_star_d], fun i hiF _ => ?_⟩
    have hi_d : i ≠ dealer := fun heq => hiF (heq ▸ Finset.mem_insert_self _ _)
    simp [AuthProtocol.state, hi_d]
  | succ r ih =>
    obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
    have hr_lt : r < R := hrR
    refine ⟨?_, fun i hiF hi_a => ?_⟩
    · simp only [AuthProtocol.state, silentTraceAuth]
      rw [ih_a]
      refine congrArg _ (funext fun src => ?_)
      unfold AuthProtocol.selectMsg
      by_cases hsrc_a : src = a_star
      · subst hsrc_a
        simp [ha_star_not_F₂, ih_a]
      · by_cases hsrc_F : src ∈ F₂
        · simp [hsrc_F, adv₂, authIsolatedAdv, hr_lt, hsrc_a]
        · have hsrc_not_A : src ∉ A := fun hsrcA =>
            hsrc_F (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, hsrcA⟩)))
          have hsend_nil :
              π.send r src (π.state A (authSilentAdv π) v_in r src) a_star = [] := by
            by_contra hne
            exact hsrc_F (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hsrc_not_A⟩,
                r, Finset.mem_range.2 hr_lt, by simp [hne]⟩)))
          simp [hsrc_F, hsrc_a, ih_rest src hsrc_F hsrc_a, hsend_nil]
    · have hi_not_A : i ∉ A := fun hiA =>
        hiF (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hi_a, hiA⟩)))
      simp only [AuthProtocol.state]
      refine congrArg₂ _ (ih_rest i hiF hi_a) (funext fun src => ?_)
      unfold AuthProtocol.selectMsg
      by_cases hsrc_a : src = a_star
      · subst hsrc_a
        simp [ha_star_not_F₂, ha_star, ih_a, authSilentAdv]
      · by_cases hsrc_F : src ∈ F₂
        · by_cases hsrc_erase : src ∈ A.erase a_star
          · have hsrc_A : src ∈ A := (Finset.mem_erase.1 hsrc_erase).2
            simp only [hsrc_F, hsrc_A, ↓reduceIte, adv₂, authIsolatedAdv, hr_lt, hi_a, hsrc_erase]
          · have hsrc_not_A : src ∉ A := fun h => hsrc_erase (Finset.mem_erase.2 ⟨hsrc_a, h⟩)
            simp only [hsrc_F, hsrc_not_A, ↓reduceIte, adv₂, authIsolatedAdv, hr_lt, hi_a,
              hsrc_erase]
        · have hsrc_not_A : src ∉ A := fun h =>
            hsrc_F (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩)))
          simp [hsrc_F, hsrc_not_A, ih_rest src hsrc_F hsrc_a]

private lemma auth_isolated_unforgeable (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    (v_in : V) {R : ℕ} {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    π.Unforgeable (authIsolatedSet π A v_in R a_star) v_in
      (authIsolatedAdv π A v_in R a_star) := by
  intro r j hjF i c hc k hk hkF
  have : Nonempty V := ⟨v_in⟩
  have hsim := auth_isolated_sim π v_in hAd ha_star (R := R)
  dsimp only [authIsolatedAdv] at hc
  split_ifs at hc with hrR hia hjer
  · simp at hc
  · have hjd : j ≠ dealer := fun heq => hAd (heq ▸ (Finset.mem_erase.1 hjer).2)
    have hkj := silentTraceAuth_signers_eq π hws Finset.univ Finset.mem_univ hjd r i c hc k hk
    exact absurd (hkj ▸ hjF) hkF
  · have hkj : k ≠ j := fun heq => hkF (heq ▸ hjF)
    obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hk₀⟩ :=
      hws A (authSilentAdv π) v_in r j i c hc k hk hkj
    rcases auth_silent_receivedAt_provenance π hws Finset.univ Finset.mem_univ
        hAd v_in r₁ src j c₀ hc₀ k hk₀ with
      ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩ |
      ⟨hkA, r', hr'1, dst', c', hc', hval', hk'⟩
    · have hka : k = a_star := Classical.by_contradiction fun hne =>
        hkF (mem_authIsolatedSet_of_mem_A π v_in R hkA hne)
      refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
      simpa only [hka, (hsim r' (by omega)).1] using hc'
    · have hka : k ≠ a_star := fun heq => hkA (heq ▸ ha_star)
      refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
      simpa only [(hsim r' (by omega)).2 k hkF hka] using hc'
  · simp at hc

/-- **Dolev–Reischuk Message Lower Bound for Authenticated Broadcast**: for any `[Nontrivial V]`
and `AuthProtocol P V S dealer` solving authenticated broadcast against `t` faults in `R` rounds on
`n ≥ t + 2` processes, there exist a faulty coalition `F` (`F.card ≤ t`), an unforgeable
omission/silent-trace adversary `adv`, and a dealer input `v` forcing honest processes to perform at
least `((t + 1) / 2) * (t / 2 + 1)` non-empty send events (and therefore emit at least as many
`SignedChain`s). -/
theorem dolevReischuk_authBroadcast_message_lb [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ honestAuthNonemptySends π F adv v R ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ π.correctMessagesSent F adv v R := by
  obtain ⟨v₀, v₁, hv_ne⟩ := exists_pair_ne V
  have : Nonempty V := ⟨v₀⟩
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => [], v₀, by simp, fun r j hj => by simp at hj, by simp, by simp⟩
  have hU_card : t + 1 ≤ (Finset.univ.erase dealer : Finset P).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ dealer), Finset.card_univ]
    omega
  let testFn : P → Bool := open Classical in fun a => decide (silentDecisionAuth π a R = v₀)
  obtain ⟨b_bad, A, hAU, hA_card, hA_prop⟩ :=
    exists_subset_majority_bool (Finset.univ.erase dealer) testFn hU_card
  have hAd : dealer ∉ A := fun h => (Finset.mem_erase.1 (hAU h)).1 rfl
  have hA_le : A.card ≤ t := by omega
  let v_in : V := if b_bad then v₁ else v₀
  have hunf₁ : π.Unforgeable A v_in (authSilentAdv π) := fun r j hj i c hc k hk hkA =>
    absurd ((silentTraceAuth_signers_eq π hsol.wellSigned Finset.univ Finset.mem_univ
      (fun heq => hAd (heq ▸ hj)) r i c hc k hk) ▸ hj) hkA
  suffices hne_sends : ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤ honestAuthNonemptySends π F adv v R by
    obtain ⟨F, adv, v, hF, hunf, hne⟩ := hne_sends
    exact ⟨F, adv, v, hF, hunf, hne,
      hne.trans (honestAuthNonemptySends_le_correctMessagesSent π F adv v R)⟩
  by_contra hlt
  push Not at hlt
  have hmsg_lt :
      honestAuthNonemptySends π A (authSilentAdv π) v_in R < A.card * (t - A.card + 1) := by
    have hprod : ((t + 1) / 2) * (t / 2 + 1) = A.card * (t - A.card + 1) := by
      rw [hA_card]
      congr 1
      omega
    exact hprod ▸ hlt A (authSilentAdv π) v_in hA_le hunf₁
  obtain ⟨a_star, ha_star, hS_raw⟩ := exists_low_indegree_target A (R := R) (t := t)
    (fun r j i => (π.send r j (π.state A (authSilentAdv π) v_in r j) i).isEmpty = true) hmsg_lt
  have hS_card : (authIsolatedIn π A v_in R a_star).card ≤ t - A.card := by
    refine le_trans (Finset.card_le_card fun j hj => ?_) hS_raw
    simpa [authIsolatedIn] using hj
  have hF₂_card : (authIsolatedSet π A v_in R a_star).card ≤ t := by
    have hcard_u : ((A.erase a_star) ∪ authIsolatedIn π A v_in R a_star).card ≤
        (A.card - 1) + (t - A.card) := by
      rw [← Finset.card_erase_of_mem ha_star]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hS_card _)
    exact (Finset.card_insert_le _ _).trans (by omega)
  have ha_star_not_F₂ := notMem_authIsolatedSet_self π A hAd v_in R ha_star
  have hsim := auth_isolated_sim π v_in hAd ha_star R le_rfl
  have hunf₂ := auth_isolated_unforgeable π hsol.wellSigned v_in hAd ha_star (R := R)
  obtain ⟨h, hha, hhF₂⟩ := exists_honest_outside_insert hF₂_card ht a_star
  have hhA : h ∉ A := fun hhA' => hhF₂ (mem_authIsolatedSet_of_mem_A π v_in R hhA' hha)
  have h_eq : v_in = silentDecisionAuth π a_star R := by
    have hval := hsol.validity A hA_le hAd (authSilentAdv π) v_in hunf₁ h hhA
    have hagree := hsol.agreement (authIsolatedSet π A v_in R a_star) hF₂_card
      (authIsolatedAdv π A v_in R a_star) v_in hunf₂ h hhF₂ a_star ha_star_not_F₂
    unfold AuthProtocol.decision silentDecisionAuth at *
    rw [hsim.2 h hhF₂ hha, hval, hsim.1] at hagree
    exact hagree
  have ha_test := hA_prop a_star ha_star
  dsimp only [v_in, testFn] at h_eq ha_test
  cases hb : b_bad <;> rw [hb] at h_eq ha_test
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h_eq ha_test
    exact ha_test h_eq.symm
  · simp only [↓reduceIte, decide_eq_true_eq] at h_eq ha_test
    exact hv_ne (h_eq.trans ha_test).symm

/-- Quadratic `(t + 1) ^ 2 / 4` form of `dolevReischuk_authBroadcast_message_lb`. -/
theorem dolevReischuk_authBroadcast_sq_lb [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ π.correctMessagesSent F adv v R := by
  obtain ⟨F, adv, v, hF, hunf, _, hmsg⟩ := dolevReischuk_authBroadcast_message_lb π hsol ht
  exact ⟨F, adv, v, hF, hunf, (dolevReischuk_bound_eq_sq_div_four t).symm ▸ hmsg⟩

end AuthBroadcastLB

/-! ### Byzantine Agreement `Ω(t²)` Lower Bound -/

section ByzantineAgreementLB

variable {P S M : Type*} [Fintype P] [DecidableEq P]

/-- **Dolev–Reischuk Message Lower Bound for Byzantine Agreement**: for any `Protocol P S M` solving
Byzantine agreement against up to `t` faults in `R` rounds on `n ≥ t + 2` processes, and any
designated `silent : M` message, there exist a faulty coalition `F` (`F.card ≤ t`), an
omission/silent-trace adversary `adv`, and an input profile `x` forcing honest processes to emit at
least `((t + 1) / 2) * (t / 2 + 1)` non-`silent` point-to-point messages. -/
theorem dolevReischuk_byzantineAgreement_message_lb (π : Protocol P S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool),
      F.card ≤ t ∧ ((t + 1) / 2) * (t / 2 + 1) ≤ honestMessagesSent π silent F adv x R := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => silent, fun _ => false, by simp, by simp⟩
  have hU_card : t + 1 ≤ (Finset.univ : Finset P).card := by rw [Finset.card_univ]; omega
  obtain ⟨v_bad, A, _, hA_card, hA_prop⟩ := exists_subset_majority_bool
    (Finset.univ : Finset P) (fun a => silentDecision π silent a false R) hU_card
  have hA_le : A.card ≤ t := by omega
  let adv₁ : ℕ → P → P → M := fun r p i => π.send r p (silentTrace π silent p false r) i
  let x₁ : P → Bool := fun _ => !v_bad
  by_contra hlt
  push Not at hlt
  have hmsg_lt : honestMessagesSent π silent A adv₁ x₁ R < A.card * (t - A.card + 1) := by
    have hprod : ((t + 1) / 2) * (t / 2 + 1) = A.card * (t - A.card + 1) := by
      rw [hA_card]; congr 1; omega
    exact hprod ▸ hlt A adv₁ x₁ hA_le
  classical
  obtain ⟨a_star, ha_star, hS_card⟩ := exists_low_indegree_target A (R := R) (t := t)
    (fun r j i => π.send r j (π.state A adv₁ x₁ r j) i = silent) hmsg_lt
  let S_of : Finset P := (Finset.univ \ A).filter fun j =>
    ∃ r ∈ Finset.range R, π.send r j (π.state A adv₁ x₁ r j) a_star ≠ silent
  let F₂ : Finset P := (A.erase a_star) ∪ S_of
  have hF₂_card : F₂.card ≤ t := by
    calc F₂.card
        ≤ (A.erase a_star).card + S_of.card := Finset.card_union_le _ _
      _ ≤ (A.card - 1) + (t - A.card) := by
          rw [Finset.card_erase_of_mem ha_star]; exact Nat.add_le_add_left hS_card _
      _ ≤ t := by omega
  have ha_star_not_F₂ : a_star ∉ F₂ := by
    intro hmem
    rcases Finset.mem_union.1 hmem with h1 | h1
    · exact (Finset.mem_erase.1 h1).1 rfl
    · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 ha_star
  let x₂ : P → Bool := fun i => if i = a_star then false else !v_bad
  let adv₂ : ℕ → P → P → M := fun r j i =>
    if i = a_star then silent
    else if j ∈ A.erase a_star then adv₁ r j i
    else π.send r j (π.state A adv₁ x₁ r j) i
  have hsim : ∀ r ≤ R,
      π.state F₂ adv₂ x₂ r a_star = silentTrace π silent a_star false r ∧
      ∀ i ∉ F₂, i ≠ a_star → π.state F₂ adv₂ x₂ r i = π.state A adv₁ x₁ r i := by
    intro r hrR
    induction r with
    | zero =>
      refine ⟨by simp [SyncProtocol.state, silentTrace, x₂], fun i _ hi => ?_⟩
      simp [SyncProtocol.state, x₂, x₁, hi]
    | succ r ih =>
      obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
      refine ⟨?_, fun i hiF hi_a => ?_⟩
      · simp only [SyncProtocol.state, silentTrace]
        rw [ih_a]
        refine congrArg _ (funext fun src => ?_)
        by_cases hsrc_a : src = a_star
        · subst hsrc_a; simp [ha_star_not_F₂, ih_a]
        · by_cases hsrc_F : src ∈ F₂
          · simp [hsrc_F, adv₂, hsrc_a]
          · have hsrc_not_A : src ∉ A := fun h =>
              hsrc_F (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩))
            have hsend_silent : π.send r src (π.state A adv₁ x₁ r src) a_star = silent := by
              by_contra hne
              exact hsrc_F (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hsrc_not_A⟩,
                  r, Finset.mem_range.2 hrR, hne⟩))
            simp [hsrc_F, hsrc_a, ih_rest src hsrc_F hsrc_a, hsend_silent]
      · simp only [SyncProtocol.state]
        refine congrArg₂ _ (ih_rest i hiF hi_a) (funext fun src => ?_)
        by_cases hsrc_a : src = a_star
        · subst hsrc_a; simp [ha_star_not_F₂, ha_star, ih_a, adv₁]
        · by_cases hsrc_F : src ∈ F₂
          · by_cases hsrc_erase : src ∈ A.erase a_star
            · have hsrc_A : src ∈ A := (Finset.mem_erase.1 hsrc_erase).2
              simp only [hsrc_F, hsrc_A, ↓reduceIte, adv₂, hi_a, hsrc_erase]
            · have hsrc_not_A : src ∉ A := fun h =>
                hsrc_erase (Finset.mem_erase.2 ⟨hsrc_a, h⟩)
              simp only [hsrc_F, hsrc_not_A, ↓reduceIte, adv₂, hi_a, hsrc_erase]
          · have hsrc_not_A : src ∉ A := fun h =>
              hsrc_F (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsrc_a, h⟩))
            simp [hsrc_F, hsrc_not_A, ih_rest src hsrc_F hsrc_a]
  obtain ⟨h, hha, hhF₂⟩ := exists_honest_outside_insert hF₂_card ht a_star
  have hhA : h ∉ A := fun hhA' => hhF₂ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hha, hhA'⟩))
  have h_eq : (!v_bad) = v_bad := by
    have hval := hsol.validity A hA_le adv₁ x₁ (!v_bad) (fun _ _ => rfl) h hhA
    have hagree := hsol.agreement F₂ hF₂_card adv₂ x₂ h hhF₂ a_star ha_star_not_F₂
    unfold SyncProtocol.decision silentDecision at *
    rw [(hsim R le_rfl).2 h hhF₂ hha, hval, (hsim R le_rfl).1, hA_prop a_star ha_star] at hagree
    exact hagree
  cases v_bad <;> simp at h_eq

/-- Quadratic `(t + 1) ^ 2 / 4` form of `dolevReischuk_byzantineAgreement_message_lb`. -/
theorem dolevReischuk_byzantineAgreement_sq_lb (π : Protocol P S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool),
      F.card ≤ t ∧ (t + 1) ^ 2 / 4 ≤ honestMessagesSent π silent F adv x R := by
  obtain ⟨F, adv, x, hF, hmsg⟩ := dolevReischuk_byzantineAgreement_message_lb π silent hsol ht
  exact ⟨F, adv, x, hF, (dolevReischuk_bound_eq_sq_div_four t).symm ▸ hmsg⟩

end ByzantineAgreementLB

/-! ### Simultaneous Tightness vs. Dolev–Strong -/

/-- **Dolev–Reischuk vs. Dolev–Strong tightness**: for `R ≥ t + 1`, `n ≥ t + 2`, and any
`[DecidableEq V] [Nontrivial V]`, `dolevStrong` simultaneously satisfies the `Ω(t²)` lower bound
`((t + 1) / 2) * (t / 2 + 1)` and the `O(n²)` upper bound `2 * (n - F.card) * (n - 1)` on the
same execution `(F, adv, v)`. -/
theorem dolevReischuk_vs_dolevStrong_tight {P V : Type*} [Fintype P] [LinearOrder P]
    [DecidableEq V] [Nontrivial V] (dealer : P) (v₀ : V) {t R : ℕ}
    (hR : t + 1 ≤ R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ (dolevStrong P V dealer v₀ t).Unforgeable F v adv ∧
        ((t + 1) / 2) * (t / 2 + 1) ≤
          (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ∧
        (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ≤
          2 * (Fintype.card P - F.card) * (Fintype.card P - 1) := by
  have hsol := dolevStrong_solvesAuthenticatedBroadcast (P := P) (V := V) dealer v₀ t hR
  obtain ⟨F, adv, v, hF, hunf, _, hlb⟩ := dolevReischuk_authBroadcast_message_lb _ hsol ht
  exact ⟨F, adv, v, hF, hunf, hlb, dolevStrong_correctMessagesSent_le dealer v₀ t F adv v R⟩

end Cslib.Distributed.Byzantine
