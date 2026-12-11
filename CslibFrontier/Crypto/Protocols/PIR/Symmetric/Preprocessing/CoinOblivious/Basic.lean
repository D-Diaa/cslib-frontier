/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Symmetric.Preprocessing

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Coin-oblivious storage barrier and posterior kernel for preprocessing SPIR

This module strengthens the plain-model batch-SPIR storage bounds of
`Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing` ([HooverPersianoYeo2026]) by disintegrating
ephemeral online client randomness through a database-independent posterior kernel.

## Main definitions

* `condLaw`: conditional `PMF` given an observable `q ω = t`.
* `RandomizedScheme.coinPosterior`, `RandomizedScheme.posteriorKernel`: database-independent
  posterior resampling kernel for online coins.
* `RandomizedScheme.postMass`, `RandomizedScheme.padDB`: truncated posterior mass and database
  zero-padding.

## Main results

* `bind_condLaw`, `bind_pure_eq_bind_condLaw`: conditional disintegration and posterior resampling
  without `[Fintype Ω]`.
* `RandomizedScheme.eval_run_eq_bind_posteriorKernel`,
  `RandomizedScheme.exists_posterior_kernel`: database-independent posterior kernel factorization.
* `RandomizedScheme.correct_le_of_reference`, `RandomizedScheme.correct_le_card_div_two_pow`:
  reference-law bound and exact coin-oblivious bound `ε ≤ |St| / 2 ^ k` for arbitrary `Ω`
  (removing `[Fintype Ω]` and the `|Ω|` factor from
  `RandomizedScheme.correct_le_card_mul_card_div_two_pow`).
* `RandomizedScheme.avg_correct_le_maxLeakage`: Sibson `α = ∞` maximal-leakage bound over any
  database family.

## References

* A. Hoover, G. Persiano, and K. Yeo, *Lower Bounds for PIR with Preprocessing from Blackbox
  Cryptography*, FOCS 2026 (full version arXiv:2607.06451v3 / IACR ePrint 2026/1384)
  [HooverPersianoYeo2026].
-/

public section

open Cslib.Probability
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing

/-! ### Conditioning a law on the value of a map -/

section Condition

variable {Ω T : Type}

open scoped Classical in
/-- The conditional law of `ν` given `q ω = t`, or `ν` itself if this event is `ν`-null. -/
@[expose] noncomputable def condLaw (ν : PMF Ω) (q : Ω → T) (t : T) : PMF Ω :=
  if h : ∃ ω ∈ {ω | q ω = t}, ω ∈ ν.support then ν.filter {ω | q ω = t} h else ν

theorem eq_of_mem_support_condLaw {ν : PMF Ω} {q : Ω → T} {t : T}
    (ht : t ∈ (ν.map q).support) {ω : Ω} (hω : ω ∈ (condLaw ν q t).support) : q ω = t := by
  obtain ⟨ω', hω', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  have h : ∃ ω ∈ {ω | q ω = t}, ω ∈ ν.support := ⟨ω', hq, hω'⟩
  simp only [condLaw, h, ↓reduceDIte, PMF.mem_support_filter_iff] at hω
  exact hω.1

private theorem map_apply_eq_tsum_indicator (ν : PMF Ω) (q : Ω → T) (t : T) :
    (ν.map q) t = ∑' ω, {ω | q ω = t}.indicator ν ω := by
  rw [PMF.map_apply]
  refine tsum_congr fun ω => ?_
  by_cases h : q ω = t
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Disintegration.** A law is the mixture of its conditional laws given the value of a map. -/
theorem bind_condLaw (ν : PMF Ω) (q : Ω → T) : (ν.map q).bind (condLaw ν q) = ν := by
  ext ω
  rw [PMF.bind_apply, tsum_eq_single (q ω)]
  · by_cases hω : ω ∈ ν.support
    · have h : ∃ ω' ∈ {ω' | q ω' = q ω}, ω' ∈ ν.support := ⟨ω, rfl, hω⟩
      simp only [condLaw, h, ↓reduceDIte]
      rw [PMF.filter_apply, ← map_apply_eq_tsum_indicator]
      have hne : (ν.map q) (q ω) ≠ 0 :=
        (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩)
      have htop : (ν.map q) (q ω) ≠ ∞ := PMF.apply_ne_top _ _
      rw [Set.indicator_of_mem (show ω ∈ {ω' | q ω' = q ω} from rfl), mul_comm (ν ω),
        ← mul_assoc, ENNReal.mul_inv_cancel hne htop, one_mul]
    · have h0 : ν ω = 0 := (PMF.apply_eq_zero_iff _ _).mpr hω
      rw [h0]
      unfold condLaw
      split_ifs with h
      · rw [PMF.filter_apply, Set.indicator_of_mem (show ω ∈ {ω' | q ω' = q ω} from rfl), h0,
          zero_mul, mul_zero]
      · rw [h0, mul_zero]
  · intro t ht
    unfold condLaw
    split_ifs with h
    · rw [PMF.filter_apply, Set.indicator_of_notMem (show ω ∉ {ω' | q ω' = t} from
        fun h' => ht h'.symm), zero_mul, mul_zero]
    · have hz : (ν.map q) t = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨ω', hω', hq⟩
        exact h ⟨ω', hq, hω'⟩
      rw [hz, zero_mul]

/-- **Posterior identity.** Post-processing `ω` together with a function of `q ω` equals first
revealing `q ω` and then resampling `ω` from its conditional law. -/
theorem bind_pure_eq_bind_condLaw {Y Z : Type} (ν : PMF Ω) (q : Ω → T) (A : T → Z)
    (f : Ω → Z → Y) :
    ν.bind (fun ω => PMF.pure (f ω (A (q ω)))) =
      ν.bind (fun ω => (condLaw ν q (q ω)).map (fun ω' => f ω' (A (q ω)))) := by
  have hR : ν.bind (fun ω => (condLaw ν q (q ω)).map (fun ω' => f ω' (A (q ω)))) =
      (ν.map q).bind (fun t => (condLaw ν q t).map (fun ω' => f ω' (A t))) := by
    rw [PMF.bind_map]
    rfl
  conv_lhs => rw [← bind_condLaw ν q]
  rw [PMF.bind_bind, hR]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ω hω => ?_
  rw [eq_of_mem_support_condLaw ht hω]
  rfl

end Condition

namespace RandomizedScheme

variable {n k : ℕ} {R St Ω Toff Tu Td : Type}
variable (P : RandomizedScheme n k R St Ω Toff Tu Td)

/-! ### The posterior kernel -/

/-- The law of the client's output given its state `s` and online transcript `τ = (τu, τd)`:
resample the online coins from their conditional law given `query s ω Q = τu`, then reconstruct. -/
@[expose] noncomputable def coinPosterior (Q : Fin k → Fin n) (s : St) (τ : Tu × Td) :
    PMF (Fin k → Bool) :=
  (condLaw (ProbComp.eval P.ωLaw) (fun ω => P.query s ω Q) τ.1).map
    (fun ω => P.reconstruct s ω Q τ.2)

/-- The client's output law given its view `(st, τoff, τu, τd)`. It depends neither on the database
nor on the server randomness, nor on `τoff`. -/
@[expose] noncomputable def posteriorKernel (Q : Fin k → Fin n) :
    St × Toff × Tu × Td → PMF (Fin k → Bool)
  | (s, _, τu, τd) => P.coinPosterior Q s (τu, τd)

private theorem eval_run_eq (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.run D Q) =
      (ProbComp.eval P.rLaw).bind fun r => (ProbComp.eval (P.setup D r)).bind fun x =>
        (ProbComp.eval P.ωLaw).bind fun ω =>
          PMF.pure (P.reconstruct x.1 ω Q (P.answer D r (P.query x.1 ω Q))) := by
  simp only [run, ProbComp.eval_bind, ProbComp.eval_pure]

private theorem eval_clientView_eq (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.clientView D Q) =
      (ProbComp.eval P.rLaw).bind fun r => (ProbComp.eval (P.setup D r)).bind fun x =>
        (ProbComp.eval P.ωLaw).bind fun ω =>
          PMF.pure (x.1, x.2, P.query x.1 ω Q, P.answer D r (P.query x.1 ω Q)) := by
  simp only [clientView, ProbComp.eval_bind, ProbComp.eval_pure]

/-- **Posterior resampling.** The client's output is the database-independent kernel
`posteriorKernel` applied to its view. -/
theorem eval_run_eq_bind_posteriorKernel (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.run D Q) = (ProbComp.eval (P.clientView D Q)).bind (P.posteriorKernel Q) := by
  rw [eval_run_eq, eval_clientView_eq]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun x => ?_))
  exact bind_pure_eq_bind_condLaw (ProbComp.eval P.ωLaw) (fun ω => P.query x.1 ω Q)
    (P.answer D r) (fun ω d => P.reconstruct x.1 ω Q d)

/-- **Posterior kernel, existential form.** No finiteness of `Ω` is needed. -/
theorem exists_posterior_kernel (Q : Fin k → Fin n) :
    ∃ K : St × Toff × Tu × Td → PMF (Fin k → Bool),
      ∀ D : Fin n → Bool,
        ProbComp.eval (P.run D Q) = (ProbComp.eval (P.clientView D Q)).bind K :=
  ⟨P.posteriorKernel Q, fun D => P.eval_run_eq_bind_posteriorKernel D Q⟩

/-! ### Transcript marginals -/

private theorem eval_serverView_eq (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.serverView D Q) =
      (ProbComp.eval P.rLaw).bind fun r => (ProbComp.eval (P.setup D r)).bind fun x =>
        (ProbComp.eval P.ωLaw).bind fun ω =>
          PMF.pure (r, x.2, P.query x.1 ω Q, P.answer D r (P.query x.1 ω Q)) := by
  simp only [serverView, ProbComp.eval_bind, ProbComp.eval_pure]

private theorem eval_onlineTranscript_eq (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval P.rLaw).bind fun r => (ProbComp.eval (P.setup D r)).bind fun x =>
        (ProbComp.eval P.ωLaw).bind fun ω =>
          PMF.pure (P.query x.1 ω Q, P.answer D r (P.query x.1 ω Q)) := by
  simp only [onlineTranscript, ProbComp.eval_bind, ProbComp.eval_pure]

theorem eval_onlineTranscript_eq_map_serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.serverView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  rw [eval_onlineTranscript_eq, eval_serverView_eq]
  simp only [PMF.map_bind, PMF.pure_map]

theorem eval_onlineTranscript_eq_map_clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.clientView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  rw [eval_onlineTranscript_eq, eval_clientView_eq]
  simp only [PMF.map_bind, PMF.pure_map]

end RandomizedScheme

/-! ### From set events to expectations -/

/-- If every event has `P₁`-probability at most its `P₂`-probability plus `η`, then the same holds
for the expectation of every `[0, 1]`-valued function. The comparison uses the single event
`{P₂ < P₁}`. -/
theorem tsum_mul_le_add_of_toOuterMeasure_le {X : Type} (P₁ P₂ : PMF X) (η : ℝ≥0∞)
    (h : ∀ A : Set X, P₁.toOuterMeasure A ≤ P₂.toOuterMeasure A + η) (g : X → ℝ≥0∞)
    (hg : ∀ x, g x ≤ 1) :
    ∑' x, P₁ x * g x ≤ ∑' x, P₂ x * g x + η := by
  classical
  set A : Set X := {x | P₂ x < P₁ x} with hAdef
  have hpt : ∀ x, P₁ x * g x ≤ P₂ x * g x + A.indicator (fun x => P₁ x - P₂ x) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hle : P₂ x ≤ P₁ x := le_of_lt hx
      calc P₁ x * g x = (P₂ x + (P₁ x - P₂ x)) * g x := by rw [add_tsub_cancel_of_le hle]
        _ = P₂ x * g x + (P₁ x - P₂ x) * g x := add_mul _ _ _
        _ ≤ P₂ x * g x + (P₁ x - P₂ x) := by
          gcongr
          exact mul_le_of_le_one_right zero_le (hg x)
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hle : P₁ x ≤ P₂ x := not_lt.mp hx
      gcongr
  have hA : P₁.toOuterMeasure A =
      P₂.toOuterMeasure A + ∑' x, A.indicator (fun x => P₁ x - P₂ x) x := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      exact (add_tsub_cancel_of_le (le_of_lt hx)).symm
    · simp only [Set.indicator_of_notMem hx, add_zero]
  have hX : ∑' x, A.indicator (fun x => P₁ x - P₂ x) x ≤ η := by
    have h1 := h A
    rw [hA] at h1
    exact (ENNReal.add_le_add_iff_left (Cslib.Probability.PMF.toOuterMeasure_ne_top P₂ A)).mp h1
  calc ∑' x, P₁ x * g x
      ≤ ∑' x, (P₂ x * g x + A.indicator (fun x => P₁ x - P₂ x) x) :=
        tsum_le_tsum hpt
    _ = ∑' x, P₂ x * g x + ∑' x, A.indicator (fun x => P₁ x - P₂ x) x := tsum_add
    _ ≤ ∑' x, P₂ x * g x + η := by gcongr

namespace RandomizedScheme

variable {n k : ℕ} {R St Ω Toff Tu Td : Type}
variable (P : RandomizedScheme n k R St Ω Toff Tu Td)

/-! ### Counting over the client state -/

/-- The truncated posterior mass `min 1 (∑ s, Pr[output = y | s, τ])` of the output `y` at the
transcript `τ`. -/
@[expose] noncomputable def postMass [Fintype St] (Q : Fin k → Fin n) (y : Fin k → Bool)
    (τ : Tu × Td) : ℝ≥0∞ :=
  min 1 (∑ s : St, P.coinPosterior Q s τ y)

/-- The client's output splits along its state and online transcript. -/
theorem eval_run_eq_bind_coinPosterior (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.run D Q) =
      ((ProbComp.eval (P.clientView D Q)).map (fun (s, _, τu, τd) => (s, (τu, τd)))).bind
        (fun p => P.coinPosterior Q p.1 p.2) := by
  rw [P.eval_run_eq_bind_posteriorKernel, PMF.bind_map]
  rfl

private theorem map_snd_apply {α β : Type} [Fintype α] (μ : PMF (α × β)) (b : β) :
    (μ.map Prod.snd) b = ∑ a, μ (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single b]
  · simp
  · intro b' hb'
    simp [Ne.symm hb']

/-- **Per-output bound.** The probability that the client outputs `y` is at most the expectation,
over the online transcript, of the truncated posterior mass of `y`. -/
theorem eval_run_apply_le [Fintype St] (D : Fin n → Bool) (Q : Fin k → Fin n)
    (y : Fin k → Bool) :
    ProbComp.eval (P.run D Q) y ≤
      ∑' τ, ProbComp.eval (P.onlineTranscript D Q) τ * P.postMass Q y τ := by
  have hT : ProbComp.eval (P.onlineTranscript D Q) =
      ((ProbComp.eval (P.clientView D Q)).map (fun (s, _, τu, τd) => (s, (τu, τd)))).map
        Prod.snd := by
    rw [eval_onlineTranscript_eq_map_clientView, PMF.map_comp]
    rfl
  rw [hT, eval_run_eq_bind_coinPosterior]
  generalize (ProbComp.eval (P.clientView D Q)).map (fun (s, _, τu, τd) => (s, (τu, τd))) = M
  rw [PMF.bind_apply, tsum_prod', tsum_comm]
  refine tsum_le_tsum fun τ => ?_
  rw [tsum_fintype, map_snd_apply]
  unfold postMass
  rcases le_total 1 (∑ s : St, P.coinPosterior Q s τ y) with h | h
  · rw [min_eq_left h, mul_one]
    exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  · rw [min_eq_right h, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    gcongr
    exact Finset.single_le_sum (f := fun s'' => P.coinPosterior Q s'' τ y) (fun _ _ => zero_le)
      (Finset.mem_univ s)

/-- Summing the truncated posterior masses over all outputs gives at most `|St|`. -/
theorem sum_postMass_le [Fintype St] (Q : Fin k → Fin n) (τ : Tu × Td) :
    ∑ y, P.postMass Q y τ ≤ Fintype.card St := by
  calc ∑ y, P.postMass Q y τ ≤ ∑ y, ∑ s : St, P.coinPosterior Q s τ y :=
        Finset.sum_le_sum fun y _ => min_le_right _ _
    _ = ∑ s : St, ∑ y, P.coinPosterior Q s τ y := Finset.sum_comm
    _ = ∑ _s : St, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun s _ => by
          have h := (P.coinPosterior Q s τ).tsum_coe
          rwa [tsum_fintype] at h
    _ = Fintype.card St := by simp

/-- **Reference-law bound.** If every database `D y` (with `D y ∘ Q = y`) has an online transcript
within `η` of a fixed law `μ` on every event, then `ε ≤ |St| / 2 ^ k + η`. -/
theorem correct_le_of_reference [Fintype St] {ε : ℝ} (Q : Fin k → Fin n)
    (D : (Fin k → Bool) → Fin n → Bool) (hD : ∀ y, D y ∘ Q = y) (μ : PMF (Tu × Td)) (η : ℝ≥0)
    (hT : ∀ y (A : Set (Tu × Td)),
      (ProbComp.eval (P.onlineTranscript (D y) Q)).toOuterMeasure A ≤ μ.toOuterMeasure A + η)
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + η := by
  have hy : ∀ y, ProbComp.eval (P.run (D y) Q) y ≤ ∑' τ, μ τ * P.postMass Q y τ + η := fun y =>
    (P.eval_run_apply_le (D y) Q y).trans
      (tsum_mul_le_add_of_toOuterMeasure_le _ _ _ (hT y) _ fun τ => min_le_left _ _)
  have hsum : ∑ y, ProbComp.eval (P.run (D y) Q) y ≤ (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
    calc ∑ y, ProbComp.eval (P.run (D y) Q) y
        ≤ ∑ y, (∑' τ, μ τ * P.postMass Q y τ + η) := Finset.sum_le_sum fun y _ => hy y
      _ = ∑' τ, μ τ * ∑ y, P.postMass Q y τ + 2 ^ k * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          simp only [Finset.mul_sum]
      _ ≤ ∑' τ, μ τ * (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
          gcongr with τ
          exact P.sum_postMass_le Q τ
      _ = (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_real at hsum
  have hε : (2 : ℝ) ^ k * ε ≤ ∑ y, (ProbComp.eval (P.run (D y) Q) y).toReal := by
    have h2 : ∑ _y : Fin k → Bool, ε = (2 : ℝ) ^ k * ε := by
      simp [Finset.sum_const, Fintype.card_bool]
    rw [← h2]
    exact Finset.sum_le_sum fun y _ => by simpa only [hD y] using hcorr (D y) Q
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
  linarith

/-- Pad a batch answer `y : Fin k → Bool` to an `n`-bit database with `false`. -/
@[expose] def padDB (y : Fin k → Bool) : Fin n → Bool :=
  fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else false

theorem padDB_comp_castLE (hkn : k ≤ n) (y : Fin k → Bool) :
    padDB (n := n) y ∘ Fin.castLE hkn = y := by
  funext j
  simp [padDB, Fin.castLE]

variable {P}

/-- **Coin-oblivious perfect bound.** A perfectly private, perfectly data-private, `ε`-correct
scheme with any online coin space satisfies `ε ≤ |St| / 2 ^ k`. This removes the factor
`Fintype.card Ω` and `[Fintype Ω]` from `RandomizedScheme.correct_le_card_mul_card_div_two_pow`
(information-theoretic counterpart for randomized online clients modeled on the counting argument
of [HooverPersianoYeo2026]). -/
theorem correct_le_card_div_two_pow [Fintype St] {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne (Fin n)
  have hT_q : ∀ D Q₀ Q₁,
      ProbComp.eval (P.onlineTranscript D Q₀) = ProbComp.eval (P.onlineTranscript D Q₁) := by
    intro D Q₀ Q₁
    rw [P.eval_onlineTranscript_eq_map_serverView, P.eval_onlineTranscript_eq_map_serverView,
      hpriv D Q₀ Q₁]
  have hT_d : ∀ D₀ D₁ Q, D₀ ∘ Q = D₁ ∘ Q →
      ProbComp.eval (P.onlineTranscript D₀ Q) = ProbComp.eval (P.onlineTranscript D₁ Q) := by
    intro D₀ D₁ Q hD
    rw [P.eval_onlineTranscript_eq_map_clientView, P.eval_onlineTranscript_eq_map_clientView,
      hdpriv D₀ D₁ Q hD]
  have h := P.correct_le_of_reference (Fin.castLE hkn) (fun y => padDB y)
    (padDB_comp_castLE hkn) (ProbComp.eval (P.onlineTranscript (fun _ => false) fun _ => j₁))
    0 ?_ hcorr
  · simpa using h
  · intro y A
    set e : Fin n → Bool := Function.update (fun _ => false) j₀ (padDB y j₀) with he
    have h1 := hT_q (padDB y) (Fin.castLE hkn) (fun _ => j₀)
    have h2 := hT_d (padDB y) e (fun _ => j₀) (funext fun _ => by simp [he])
    have h3 := hT_q e (fun _ => j₀) (fun _ => j₁)
    have h4 := hT_d e (fun _ => false) (fun _ => j₁)
      (funext fun _ => by simp [he, Function.update_of_ne (Ne.symm hj)])
    rw [h1.trans (h2.trans (h3.trans h4))]
    simp

variable (P)

/-- **Maximal-leakage form.** For every family of databases, the summed success probability
is at most the Sibson `α = ∞` sum of the client view laws. -/
theorem avg_correct_le_maxLeakage (Q : Fin k → Fin n) (D : (Fin k → Bool) → (Fin n → Bool)) :
    (∑ y : Fin k → Bool, (ProbComp.eval (P.run (D y) Q) y).toReal) ≤
      ∑' v : St × Toff × Tu × Td,
        (Finset.univ.sup' Finset.univ_nonempty
          fun y => ProbComp.eval (P.clientView (D y) Q) v).toReal := by
  set S : St × Toff × Tu × Td → ℝ≥0∞ := fun v =>
    Finset.univ.sup' Finset.univ_nonempty fun y => ProbComp.eval (P.clientView (D y) Q) v with hS
  have hle : ∀ v y, ProbComp.eval (P.clientView (D y) Q) v ≤ S v := fun v y =>
    Finset.le_sup' (fun y => ProbComp.eval (P.clientView (D y) Q) v) (Finset.mem_univ y)
  have hSle : ∀ v, S v ≤ ∑ y, ProbComp.eval (P.clientView (D y) Q) v := fun v =>
    Finset.sup'_le _ _ fun y _ => Finset.single_le_sum (f := fun y =>
      ProbComp.eval (P.clientView (D y) Q) v) (fun _ _ => zero_le) (Finset.mem_univ y)
  have hSv : ∀ v, S v ≠ ∞ := fun v => ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) (hSle v)
  have htot : ∑' v, S v ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑ y : Fin k → Bool, (1 : ℝ≥0∞)) (by simp) ?_
    calc ∑' v, S v ≤ ∑' v, ∑ y, ProbComp.eval (P.clientView (D y) Q) v := tsum_le_tsum hSle
      _ = ∑ y, ∑' v, ProbComp.eval (P.clientView (D y) Q) v :=
          Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
      _ = ∑ y : Fin k → Bool, (1 : ℝ≥0∞) := by simp only [PMF.tsum_coe]
  have hmain : ∑ y, ProbComp.eval (P.run (D y) Q) y ≤ ∑' v, S v := by
    calc ∑ y, ProbComp.eval (P.run (D y) Q) y
        = ∑ y, ∑' v, ProbComp.eval (P.clientView (D y) Q) v * P.posteriorKernel Q v y := by
          simp only [P.eval_run_eq_bind_posteriorKernel, PMF.bind_apply]
      _ ≤ ∑ y, ∑' v, S v * P.posteriorKernel Q v y :=
          Finset.sum_le_sum fun y _ => tsum_le_tsum fun v => by
            gcongr
            exact hle v y
      _ = ∑' v, S v * ∑ y, P.posteriorKernel Q v y := by
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          simp only [Finset.mul_sum]
      _ = ∑' v, S v := by
          refine tsum_congr fun v => ?_
          have h := (P.posteriorKernel Q v).tsum_coe
          rw [tsum_fintype] at h
          rw [h, mul_one]
  ennreal_to_real using hmain

end RandomizedScheme

/- Tight infinite-`Ω` witness (`n = 2, k = 1, St = Unit, Ω = ℕ`): checks
`correct_le_card_div_two_pow` (`1 / 2 ≤ |Unit| / 2 ^ 1`) and `avg_correct_le_maxLeakage`
(`∑_{y : Fin 1 → Bool} 1 / 2 = 1 ≤ 1`) without `[Fintype Ω]`. -/
private example :
    let P : RandomizedScheme 2 1 Bool Unit ℕ Unit Unit Bool :=
      { rLaw := ProbComp.uniform Bool
        ωLaw := pure 0
        setup := fun _ _ => pure ((), ())
        query := fun _ _ _ => ()
        answer := fun _ r _ => r
        reconstruct := fun _ _ _ r => fun _ => r }
    P.IsPerfectlyPrivate ∧ P.IsPerfectlyDataPrivate ∧ P.IsCorrectWith (1 / 2 : ℝ) ∧
      ((1 / 2 : ℝ) ≤ (Fintype.card Unit : ℝ) / 2 ^ 1) ∧
      ((∑ y : Fin 1 → Bool, (ProbComp.eval (P.run (fun _ => y 0) 0) y).toReal) ≤
        ∑' v : Unit × Unit × Unit × Bool,
          (Finset.univ.sup' Finset.univ_nonempty fun y : Fin 1 → Bool =>
            ProbComp.eval (P.clientView (fun _ => y 0) 0) v).toReal) := by
  intro P
  have hpriv : P.IsPerfectlyPrivate := fun _ _ _ => rfl
  have hdpriv : P.IsPerfectlyDataPrivate := fun _ _ _ _ => rfl
  have hcorr : P.IsCorrectWith (1 / 2 : ℝ) := fun D Q => by
    have hev : ProbComp.eval (P.run D Q) = (PMF.uniformOfFintype Bool).map fun r _ => r := by
      simp [P, RandomizedScheme.run, ProbComp.eval_uniform]
    rw [hev, PMF.map_apply, tsum_eq_single (D (Q 0))]
    · have heq : D ∘ Q = fun _ => D (Q 0) := funext fun i => congrArg (D ∘ Q) (Fin.eq_zero i)
      simp [heq, PMF.uniformOfFintype_apply]
    · intro b hb
      have hne : D ∘ Q ≠ fun _ => b := fun h => hb (congrFun h 0).symm
      simp [hne]
  exact ⟨hpriv, hdpriv, hcorr,
    P.correct_le_card_div_two_pow (by decide) (by decide) hpriv hdpriv hcorr,
    P.avg_correct_le_maxLeakage 0 (fun y _ => y 0)⟩

end Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
